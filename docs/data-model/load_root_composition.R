# Load the Root Composition data (root-composition.json) in R.
#   Rscript load_root_composition.R [path/to/root-composition.json]
# Needs the jsonlite package: install.packages("jsonlite").
# Every column is explained in the terms table (rc$terms).
library(jsonlite)

args <- commandArgs(trailingOnly = TRUE)
path <- if (length(args) > 0) args[1] else "root-composition.json"
rc <- fromJSON(path, simplifyDataFrame = TRUE)

cat("Root Composition", rc$repo_version, "schema", rc$schema_version, "\n")
for (name in c("claims", "proofs", "lean_theorems", "moves", "fields", "axioms", "pages", "terms")) {
  cat(" ", name, ":", NROW(rc[[name]]), "\n")
}

# Proofs by route and scope
print(table(rc$proofs$novelty, rc$proofs$scope))

# Each proof with its claim's text and importance
proofs <- merge(rc$proofs[, c("id", "claim", "name", "novelty", "scope", "rigor")],
                rc$claims[, c("id", "text", "importance")],
                by.x = "claim", by.y = "id", suffixes = c("", "_claim"))
head(proofs[order(-proofs$importance), c("id", "name", "novelty", "importance")])
