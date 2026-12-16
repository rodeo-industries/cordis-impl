# Public discussion and correction check

Checked 2026-11-15. This is a record of the public sources inspected, not a
claim that no private discussion or unindexed correction exists. No messages
were sent to the authors or to public issue trackers.

## Official paper

- [arXiv record](https://arxiv.org/abs/2608.25512): the submission history lists
  only v1, submitted 2026-08-26. The current PDF was downloaded and compared
  with the v1 paper used for this formalization; they are byte-identical, with
  SHA-256 `390775dbc9debdcf2ed1b076eed013387ca057630be3cb594617b2b742e48cf0`.
- [Authors' paper repository](https://github.com/cordiverse/paper): the README
  says revision is ongoing and acknowledges corrections to earlier drafts.
  It does not identify corrections to the specific statements audited here.
  The inspected commit history ends on 2026-08-28 with the arXiv link update.
  The repository has neither Issues nor Discussions enabled. An updated
  repository metadata timestamp is not evidence of a revised paper.

Thus no published replacement for the v1 text, or author-endorsed erratum
addressing these particular counterexamples, was found in the inspected
official sources.

## A directly relevant public mechanization

[Termina1/dgamma](https://github.com/Termina1/dgamma) is an Idris 2
mechanization of an earlier draft. Its numbering differs from v1. Its
[main README at the inspected commit](https://github.com/Termina1/dgamma/blob/f85cd16719ba4b424be4af84942e339b003dd1a4/README.md)
and [notes](https://github.com/Termina1/dgamma/blob/f85cd16719ba4b424be4af84942e339b003dd1a4/NOTES.md)
were inspected; the commit is dated 2026-08-21, before arXiv v1.

It publicly documents overlapping concerns:

- Tests applying one fixed inverse do not establish agreement between two
  different inverses captured at related origins. This is the same distinction
  behind our v1 Lemma 32 counterexample (their draft Lemma 35).
- Raw names can be removed and reused. Historical birth identities and current
  live-name identities need different treatment in renaming and deletion.
- Literal deletion of every action at an actor can erase external retirement
  commands, changing the remaining execution.
- Support and child-registration provenance need explicit assumptions. DGamma
  uses additional finite-catalog/rank machinery; its result must not be
  transferred to our native registry without proving the connection.

Its confluence branch is especially relevant to the ordering repair:
[notes at commit 8cc93b5](https://github.com/Termina1/dgamma/blob/8cc93b5a19565d6c4e13841ce8fa52cfd0c4a05e/NOTES.md),
dated 2026-09-10, discuss the conflict between preserving root order, placing
every root command before lifecycle work, and provision declarations that
must first be released. The sections “R195 findings decisions synchronized”
and “R205”/“Erratum update” replace unconditional placement at the front with
placement at admissible cuts, respecting release barriers and root order.
They explicitly distinguish this diagnosis from a full-paper counterexample
under every metatheorem premise. Their
[branch README](https://github.com/Termina1/dgamma/blob/8cc93b5a19565d6c4e13841ce8fa52cfd0c4a05e/README.md)
still records missing operational assembly and synchronization proofs for
confluence (draft Theorem 73, corresponding to v1 Theorem 80).

This is substantive prior public discussion of overlapping proof issues. It
is not a correction issued by the paper's authors, nor a completed proof of
the amended confluence theorem. We inspected the public statements and
modeling notes; we did not build or independently audit the Idris package.
Its larger model changes are not adopted merely because its README reports
checked proofs. Our Lean counterexamples and positive repairs remain the
evidence for our own claims.

## Related implementation discussion

- [cordiverse/cordis issue 194](https://github.com/cordiverse/cordis/issues/194)
  describes asynchronous updates racing with later updates and lifecycle
  changes. It is related implementation evidence, not a derivation of a
  runtime failure from our particular paper counterexamples.
- [PR 202](https://github.com/cordiverse/cordis/pull/202), proposing replay of
  stale update handlers, was open and unmerged when checked.
- [PR 204](https://github.com/cordiverse/cordis/pull/204), concerning entries
  removed or disabled during initialization, was closed without merging.
  Neither proposal should be described as a released correction on this
  evidence. We have not audited all subsequent runtime commits for equivalent
  fixes through other changes.
- [oss.olai issue 1](https://github.com/juspay/oss.olai/issues/1) discusses
  provider ownership, teardown, and the scope of verification guarantees in
  an adopting implementation. Some comments identify themselves as agent
  work. It is not independent author confirmation of the paper defects.

Searches included the arXiv identifier and paper title; English and Chinese
terms for errors, corrections, proofs and confluence; and public GitHub
issues, commits and mechanization repositories. The positive finding is that
relevant proof criticism already exists publicly. The official v1 PDF remains
unchanged in the sources checked.
