# Governance

How decisions are made in this project, and who makes them.

## The maintainer

Brennan Pope ([BrennanRPope](https://github.com/BrennanRPope)) started the project and is its maintainer. The maintainer decides:

- **What merges.** An ordinary change goes into main by itself once CI and its review pass. A change to the axioms or core
  results, the version, or the path to main, and one that takes a result away, waits for the maintainer. A repeat may go without waiting when the review confirms
  that the fact that stays says the same or more
  ([what waits](REVIEW.md#what-waits-for-the-maintainer)).
- **What counts as a result.** A page's status mark (W, O, S or X; [TREE.md](TREE.md)), what joins the "What's here that could help
  mathematicians" catalogue, and which leads clear the five boxes in [LEADS.md](LEADS.md) for the README.
- **Names and notation.** New names follow the literature first ([CONTRIBUTING.md](../CONTRIBUTING.md)); where a choice
  is left, it is the maintainer's. The 1.0 names are frozen once 1.0 ships.
- **What CI gates on.** Which checks are framework checks and run on every push (`tools/checks_framework.txt`).
- **Releases.** When the version changes, what goes in each release, and when 1.0 happens
  ([ROADMAP.md](ROADMAP.md)).

## How decisions are made

Open questions are discussed in issues and pull requests, in the open. Anyone can argue for a change; the strongest
argument is evidence: a citation, a proof, a counterexample or a check. Where the maintainer has settled a question,
the decision and its reason are written down in the repo (in the topic's README, in [ROADMAP.md](ROADMAP.md), or in
[NAMES.md](NAMES.md) and [NAMING-COLLISIONS.md](NAMING-COLLISIONS.md) for names), so nobody has to ask twice.

## Reviews

Every pull request needs CI to pass and a review that ends in approve. [REVIEW.md](REVIEW.md) says who reviews, what
they check and how a finding is written. A pull request that changes a math claim needs the evidence for the change in
the pull request itself.

## Versions and the changelog

- A version changes only when `VERSION` is bumped, never with each commit. A pull request changes it only when the maintainer is making a release.
- Each release adds a `## vX.Y.Z` section to [CHANGELOG.md](../CHANGELOG.md), and the release workflow tags it and
  publishes it; Zenodo archives each release under its own DOI, listed in the changelog's version history.
- Releases are minor bumps (0.1.0, 0.2.0, …) until 1.0. There are no patch releases.
- Since Dec 15, 2026, axiom changes go to main when they are ready, with no version change; a release comes only when there is a result worth announcing, and only when the maintainer decides to release, so that each version has a clear headline result ([DECISIONS.md](DECISIONS.md)). This replaces the Dec 2 rule that every axiom change raises the minor version.
- After 1.0, changing a definition, notation or theorem name means 2.0; new results that leave the base untouched
  come as 1.x releases.

## Issue labels

- `good first issue`: small and self-contained, a good place to start.
- `help wanted`: work the maintainer would like help with.
- `bug`: a mistake in a claim, a proof, a check or a tool.
- `documentation`: setup, guides and write-ups.
- `enhancement`: a proposed result, topic or tool.
- `question`: a question rather than a change.

## Becoming a maintainer

The project has one maintainer today. Someone who contributes steadily and carefully over time may be asked to help
review; that is the maintainer's call.
