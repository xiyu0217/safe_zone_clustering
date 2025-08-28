# ===============================================================
# Car Evaluation
# ===============================================================

pkgs <- c("readr","ggplot2","cluster","clusterCrit","mclust","aricode","scales")
new <- pkgs[!(pkgs %in% installed.packages()[,"Package"])]
if (length(new)) install.packages(new, repos = "https://cloud.r-project.org")
invisible(lapply(pkgs, library, character.only = TRUE))
theme_set(theme_minimal(base_size = 14))
set.seed(2025)

# 1) Load Car Evaluation
tmp_path <- tempfile(fileext = ".data")
download.file("https://archive.ics.uci.edu/ml/machine-learning-databases/car/car.data",
              destfile = tmp_path, quiet = TRUE)
cols_expected <- c("buying","maint","doors","persons","lug_boot","safety","class")
car_df <- try(readr::read_csv(tmp_path, col_names = cols_expected, show_col_types = FALSE), silent = TRUE)
if (inherits(car_df, "try-error") || !is.data.frame(car_df)) {
  car_df <- read.csv(tmp_path, header = FALSE, stringsAsFactors = FALSE)
  stopifnot(ncol(car_df) == 7); names(car_df) <- cols_expected
}
stopifnot(is.data.frame(car_df), ncol(car_df)==7, all(names(car_df)==cols_expected))
stopifnot(nrow(car_df) == 1728)
for (j in seq_len(ncol(car_df))) car_df[[j]] <- as.factor(car_df[[j]])
cat_cols <- cols_expected[1:6]
num_cols <- character(0)  # all categorical
y_fac    <- car_df$class
R        <- nlevels(y_fac)
y_int    <- as.integer(y_fac)

# 2) Safe-Zone helpers
eps <- 1e-12
KL_vec <- function(p, q) sum(p * (log(p + eps) - log(q + eps)))  # KL(p||q)

build_pi_sup <- function(df, cats, y_int, R, alpha=1.0){
  out <- setNames(vector("list", length(cats)), cats)
  prior <- (tabulate(y_int, nbins=R) + alpha) / (length(y_int) + R*alpha)
  for (l in cats){
    lv <- levels(df[[l]])
    M  <- matrix(NA_real_, nrow=length(lv), ncol=R, dimnames=list(lv, paste0("c",1:R)))
    for (v in lv){
      idx <- which(df[[l]]==v); cnt <- tabulate(y_int[idx], nbins=R)
      M[v,] <- (cnt + alpha*prior) / (length(idx) + alpha*R)
    }
    out[[l]] <- M
  }
  out
}
build_pi0 <- function(df, cats, y_int, R, alpha=1.0){
  out <- setNames(vector("list", length(cats)), cats)
  prior <- (tabulate(y_int, nbins=R) + alpha) / (length(y_int) + R*alpha)
  for (l in cats){
    lv <- levels(df[[l]])
    M  <- matrix(rep(prior, each=length(lv)), nrow=length(lv), ncol=R,
                 dimnames=list(lv, paste0("c",1:R)))
    out[[l]] <- M
  }
  out
}

pi_sup <- build_pi_sup(car_df, cat_cols, y_int, R, alpha = 1.0)
pi0    <- build_pi0 (car_df, cat_cols, y_int, R, alpha = 1.0)

USE_UNIFORM_TAU <- FALSE
if (USE_UNIFORM_TAU) {
  tau_l <- setNames(rep(1, length(cat_cols)), cat_cols)
} else {
  tau_l <- setNames(1 / log(1 + sapply(cat_cols, function(l) nrow(pi0[[l]]))), cat_cols)
}

total_KL <- function(alpha, pi0, pisup, tau_l){
  tot <- 0
  for (l in names(pi0)){
    w <- tau_l[[l]]; a_eff <- max(0, min(1, alpha*w))
    for (v in rownames(pi0[[l]])){
      p0 <- pi0[[l]][v,]; ps <- pisup[[l]][v,]
      p  <- (1 - a_eff)*p0 + a_eff*ps
      tot <- tot + w * KL_vec(p, p0)
    }
  }
  tot
}
find_alpha <- function(rho, pi0, pisup, tau_l, tol=1e-4, maxit=40){
  lo <- 0; hi <- 1
  if (total_KL(hi, pi0, pisup, tau_l) <= rho) return(1.0)
  for (i in 1:maxit){
    mid <- 0.5*(lo+hi); f <- total_KL(mid, pi0, pisup, tau_l)
    if (abs(f - rho) < tol) return(mid)
    if (f > rho) hi <- mid else lo <- mid
  }
  0.5*(lo+hi)
}
build_pi_sz <- function(alpha, pi0, pisup, tau_l){
  out <- pisup
  for (l in names(out)){
    w <- tau_l[[l]]; a_eff <- max(0, min(1, alpha*w))
    out[[l]] <- (1 - a_eff)*pi0[[l]] + a_eff*pisup[[l]]
  }
  out
}
encode_to_Z <- function(df, cats, pi_tables, num_cols=character(0)){
  blocks <- lapply(cats, function(l){
    lv <- levels(df[[l]]); M <- pi_tables[[l]]
    stopifnot(!is.null(rownames(M)), all(rownames(M)==lv))
    M[df[[l]], , drop=FALSE]
  })
  Z_cat <- do.call(cbind, blocks)
  if (length(num_cols)) {
    Z_num <- as.matrix(df[, num_cols, drop=FALSE])
    cbind(Z_cat, Z_num)
  } else Z_cat
}
standardizer <- function(Z){
  mu <- colMeans(Z); sd <- apply(Z,2,sd); sd[sd<1e-6] <- 1
  list(mu=mu, sd=sd,
       scale=function(Znew) sweep(sweep(Znew,2,mu,"-"),2,sd,"/"))
}

# 3) Common geometry (TE alpha=1) & public distance
Z_sup    <- encode_to_Z(car_df, cat_cols, pi_sup, num_cols)
std      <- standardizer(Z_sup)
Z_common <- std$scale(Z_sup)
dist_common <- dist(Z_common)

kmodes_basic <- function(df_cat, K, nstart=15, max_iter=60, seed=NULL){
  X <- do.call(cbind, lapply(df_cat, function(f) as.integer(f)))
  n <- nrow(X); p <- ncol(X)
  if (!is.null(seed)) set.seed(seed)
  best_loss <- Inf; best_cl <- NULL
  nbins <- apply(X, 2, max)
  for (st in 1:nstart){
    modes <- X[sample.int(n, K), , drop=FALSE]
    cl    <- rep(0L, n)
    for (it in 1:max_iter){
      dmat <- sapply(1:K, function(k) rowSums(X != matrix(modes[k,], n, p, byrow=TRUE)))
      new_cl <- max.col(-dmat)
      new_modes <- modes
      for (k in 1:K){
        idx <- which(new_cl==k)
        if (length(idx)==0){
          new_modes[k,] <- X[sample.int(n,1),]
        } else {
          for (j in 1:p){
            tab <- tabulate(X[idx,j], nbins=nbins[j])
            new_modes[k,j] <- which.max(tab)
          }
        }
      }
      if (all(new_modes == modes)) { cl <- new_cl; break }
      modes <- new_modes; cl <- new_cl
    }
    loss <- sum(rowSums(X != modes[cl, , drop=FALSE]))
    if (loss < best_loss) { best_loss <- loss; best_cl <- cl }
  }
  best_cl
}

# Precompute TE/KModes labels
K_grid <- 2:10
SEEDS  <- 1:12
precomp_list <- lapply(K_grid, function(K){
  lapply(SEEDS, function(s){
    set.seed(s)
    cl_te <- kmeans(Z_common, centers = K, nstart = 50)$cluster
    cl_kp <- kmodes_basic(car_df[, cat_cols, drop=FALSE], K=K, nstart=10, max_iter=50, seed=s)
    data.frame(K=K, seed=s, cl_te=I(list(cl_te)), cl_kp=I(list(cl_kp)))
  })
})
precomp <- as.data.frame(do.call(rbind, lapply(precomp_list, function(x) do.call(rbind, x))))

# 4) Sweep ρ → SAFE/NONINF vs KP only
rho_grid <- c(1e-4, 5e-4, 1e-3, 0.002, 0.005, 0.01, 0.02, 0.05, 0.10, 0.20, 0.35, 0.50)

metrics_one <- function(cl, dist_eu, X_scaled, y_fac){
  sil <- suppressWarnings(mean(cluster::silhouette(cl, dist_eu)[,3], na.rm = TRUE))
  crit <- try(clusterCrit::intCriteria(as.matrix(X_scaled), as.integer(cl),
                                       c("Calinski_Harabasz","Davies_Bouldin")), silent = TRUE)
  if (inherits(crit,"try-error")) { ch <- NA_real_; db <- NA_real_ }
  else { ch <- as.numeric(crit$calinski_harabasz); db <- as.numeric(crit$davies_bouldin) }
  ari <- mclust::adjustedRandIndex(cl, y_fac)
  nmi <- aricode::NMI(as.integer(cl), as.integer(y_fac))
  c(ARI=ari, NMI=nmi, Sil=sil, CH=ch, DB=db)
}
eps_sil <- 0.01; eps_ch <- 50; eps_db <- 0.02

safe_by_rho_list <- lapply(rho_grid, function(rho){
  alpha <- find_alpha(rho, pi0, pi_sup, tau_l)
  pi_sz <- build_pi_sz(alpha, pi0, pi_sup, tau_l)
  Z_sz  <- std$scale( encode_to_Z(car_df, cat_cols, pi_sz, num_cols) )
  rows <- lapply(seq_len(nrow(precomp)), function(i){
    K   <- precomp$K[i]; s <- precomp$seed[i]
    cl_kp <- precomp$cl_kp[[i]]
    set.seed(s)
    cl_sz <- kmeans(Z_sz, centers = K, nstart = 50)$cluster
    m_kp <- metrics_one(cl_kp, dist_common, Z_common, y_fac)
    m_sz <- metrics_one(cl_sz, dist_common, Z_common, y_fac)
    dKP  <- m_sz - m_kp
    SAFE_KP   <- (dKP["ARI"] >= 0 & dKP["NMI"] >= 0 &
                    dKP["Sil"] >= 0 & dKP["CH"]  >= 0 & dKP["DB"] <= 0)
    NONINF_KP <- ((dKP["ARI"] >= 0 | dKP["NMI"] >= 0) &
                    dKP["Sil"] >= -eps_sil & dKP["CH"] >= -eps_ch & dKP["DB"] <= eps_db)
    data.frame(rho=rho, alpha=alpha, K=K, seed=s,
               SAFE_KP=SAFE_KP, NONINF_KP=NONINF_KP)
  })
  do.call(rbind, rows)
})
safe_by_rho <- as.data.frame(do.call(rbind, safe_by_rho_list))

agg_prob <- aggregate(cbind(SAFE_KP, NONINF_KP) ~ rho + K, data = safe_by_rho, FUN = mean)
alpha_map <- aggregate(alpha ~ rho, data = safe_by_rho, FUN = function(x) x[1])
agg_prob <- merge(agg_prob, alpha_map, by = "rho", all.x = TRUE)

# 5) Two heatmaps
plot_heat <- function(df, value_col, title){
  ggplot(df, aes(x = factor(rho), y = factor(K), fill = .data[[value_col]])) +
    geom_tile(color="white") +
    scale_fill_gradient(limits=c(0,1), low="#f7fbff", high="#08306b",
                        labels=scales::percent) +
    labs(title=title, x=expression(rho), y="K", fill="Probability") +
    theme(panel.grid = element_blank(),
          axis.text.x = element_text(angle=45, hjust=1),
          plot.title = element_text(face="bold"))
}
p_safe_kp   <- plot_heat(agg_prob, "SAFE_KP",   "Car — SAFE Probability vs KModes")
p_noninf_kp <- plot_heat(agg_prob, "NONINF_KP", "Car — Non-Inferior Probability vs KModes")

# 6) One line plot at a representative ρ
RHO_SEL <- 0.20
alpha_sel <- find_alpha(RHO_SEL, pi0, pi_sup, tau_l)
pi_sz_sel <- build_pi_sz(alpha_sel, pi0, pi_sup, tau_l)
Z_sz_sel  <- std$scale( encode_to_Z(car_df, cat_cols, pi_sz_sel, num_cols) )
dist_sz   <- dist(Z_sz_sel)
metrics_one_sz <- function(cl) metrics_one(cl, dist_sz, Z_sz_sel, y_fac)

res_rows <- list(); idx <- 1
for (K in K_grid){
  for (s in SEEDS){
    set.seed(s)
    cl_sz <- kmeans(Z_sz_sel, centers = K, nstart = 50)$cluster
    cl_kp <- kmodes_basic(car_df[, cat_cols, drop=FALSE], K=K, nstart=10, max_iter=50, seed=s)
    m_sz <- metrics_one_sz(cl_sz)
    m_kp <- metrics_one_sz(cl_kp)
    res_rows[[idx]] <- data.frame(K=K, seed=s,
                                  ARI_TE=m_sz["ARI"], NMI_TE=m_sz["NMI"], Sil_TE=m_sz["Sil"], CH_TE=m_sz["CH"], DB_TE=m_sz["DB"],
                                  ARI_KP=m_kp["ARI"], NMI_KP=m_kp["NMI"], Sil_KP=m_kp["Sil"], CH_KP=m_kp["CH"], DB_KP=m_kp["DB"])
    idx <- idx + 1
  }
}
res_byK <- do.call(rbind, res_rows)
med_byK <- aggregate(. ~ K, data = res_byK[, !(names(res_byK) %in% "seed")], FUN = median, na.rm = TRUE)

n <- nrow(med_byK)
plot_long <- data.frame(
  K      = rep(med_byK$K, times = 5*2),
  Metric = factor(rep(rep(c("ARI","NMI","Sil","CH","DB"), each = n), times = 2),
                  levels = c("ARI","NMI","Sil","CH","DB")),
  Method = factor(rep(c("KModes","TE+KMeans (SZ)"), each = 5*n),
                  levels = c("KModes","TE+KMeans (SZ)")),
  Score  = c(med_byK$ARI_KP, med_byK$NMI_KP, med_byK$Sil_KP, med_byK$CH_KP, med_byK$DB_KP,
             med_byK$ARI_TE, med_byK$NMI_TE, med_byK$Sil_TE, med_byK$CH_TE, med_byK$DB_TE)
)

p_quality <- ggplot(plot_long, aes(x = K, y = Score, color = Method)) +
  geom_line(size=1) + geom_point(size=2) +
  facet_wrap(~Metric, scales = "free_y", ncol = 3) +
  scale_color_manual(values = c("KModes" = "#d95f02", "TE+KMeans (SZ)" = "#1b9e77")) +
  labs(title = "Car — Clustering Quality vs K (computed in SZ geometry)",
       subtitle = sprintf("rho = %.3f, alpha = %.3f; internal indices in the same SZ space",
                          RHO_SEL, alpha_sel),
       x = "K", y = "Score", color = "Method") +
  theme(legend.position = "bottom", plot.title = element_text(face="bold"))

p_safe_kp
p_noninf_kp
p_quality

