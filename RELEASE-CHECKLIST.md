<!-- This file was drafted by Claude (Opus 5.6), 2026-12-30, from Benjamin's initial list and a
     survey of this repo, the Rocq SF repo, and the live web site. Not yet reviewed. -->

# SFL release checklist

Part 1 is for the first public release only. Part 2 is to be repeated for every release.
Items marked **(blocker)** should be done before anything is announced.

# Part 1: The first public release

## Decisions to make first

Other items depend on these.

- [ ] Choose the version number. It is now `0.1.0`; `1.0` says "ready to teach from."
- [ ] Decide which chapters and volumes to include. At present, `scripts/release_chapters.json`
  lists every chapter of all three volumes.
- [ ] Decide which variants to publish. At present, `make release` packages only the student
  variant. Instructors will also want the terse and solutions variants (and perhaps grading).
- [ ] Choose permanent URLs. Existing links to the Rocq volumes (`/lf-current/`, etc.) must keep
  working, and both series have an `lf`, so the simplest scheme is to put everything for Lean
  under `/lean/` and leave the Rocq files where they are.
- [ ] Decide whether to release on Lean 4.35 or move to 4.36 first. (The autograder is the hard
  part of moving.)
- [ ] Decide whether to include the in-browser exercise editor. It is experimental, has a known
  bug, and is off by default, so the simplest choice is to leave it out.

## Web site

- [ ] Design a new top-level landing page that presents the Rocq and Lean versions as equals. The
  current page (`~/s/toplevel/index.html`) says that SF is written in Rocq and lists its seven
  volumes.
- [ ] Move the current page's content to a Rocq series page.
- [ ] Write a Lean series page, with links to the HTML and zip file for each volume.
- [ ] Decide which repo holds the landing page. At present, every `make export` in the Rocq repo
  overwrites it.
- [ ] Fix the domain **(blocker)**. On 2026-12-30, `http://softwarefoundations.org` redirected
  correctly to the Penn site, but `https://softwarefoundations.org` did not answer, and
  `https://www.softwarefoundations.org` showed a domain-parking page.
- [ ] Set `sflHomepage` in `SFLMeta/Volume.lean`, which appears in the recommended citation, to
  the new Lean page. It now points to GitHub.
- [ ] Update the README, which sends readers to the CIS 5000 page for the HTML version, and fill
  in the GitHub repo's description and homepage.

## Visual theme

- [ ] Fix the missing background image **(blocker)**. The style sheet in `SFLMeta/Theme.lean` asks
  for `assets/prog_lang_bg.jpg`, one of the Rocq version's images, but the file is not in this
  repo or in the generated HTML.
- [ ] Choose a placeholder that involves no photographs, such as a geometric pattern with one color
  per volume.
- [ ] Make a cover image or icon for each volume, for use on the landing page.
- [ ] Later: replace the placeholder with something personal, such as abstract photographs of
  another subject.

## Release machinery

`make release` already builds the student variant of each volume, checks it for leaked developer
notes, and makes the zip files. The following pieces of the Rocq `make export` have no counterpart
here yet:

- [ ] Copy the results to versioned directories (`lf-1.0`) with `lf-current` links to them, so that
  old versions stay available.
- [ ] Copy the site to Eniac with `rsync`, with a dry run first.
- [ ] Support a beta release, which is published without changing the `-current` links.
- [ ] Refuse to release if there are `NOW` notes, if the two version numbers in `lakefile.toml`
  differ, if the working tree is not clean, or if the version has already been published.
- [ ] Tag the commit and create a GitHub release with the zip files attached.

One piece is new:

- [ ] Build every packaged zip file from scratch, outside the repo, as a reader would.

## License

Apache 2.0 seems fine: it is permissive, it is already in place, and it is what Lean and Mathlib
use. (This is not legal advice.) Some details need attention:

- [ ] Put `LICENSE` and `NOTICE` in every zip file **(blocker)**. The generated projects now contain
  neither.
- [ ] Add a short license statement to each Preface or to the shared Credits, and to the web pages.
- [ ] Confirm that we may license the material adapted from Rocq SF under Apache. The public Rocq
  version is under an MIT-style license, and its Preface names Benjamin as author of record for
  _Logical Foundations_ and _Programming Language Foundations_. Then say so in `NOTICE`, which now
  says only that Rocq SF has "its own separate license terms."
- [ ] Decide what to do about the Rocq sources in `old/`. They include solutions and are already
  public in this repo, whereas the `LICENSE` file in the Rocq development repo says that its sources
  are not open source. Check with the Bochum authors about `old/bochum-lf-updates`. (Deleting files
  does not remove them from the Git history.)
- [ ] Decide whether contributors should do anything more than accept the README's "same terms"
  paragraph. Rocq SF asks for copyright assignment.
- [ ] Check that the plan to publish a hardcopy with Springer Nature is compatible with an open
  license, before release.
- [ ] If the in-browser editor is included, include the notices for the third-party code that it
  uses.

## Content

- [ ] Go through the chapter status table (issue #89). It was last updated in September and shows
  most of the later chapters as not yet checked, humanified, or proofread.
- [ ] Triage the open issues, using a GitHub milestone for the ones that must be fixed first.
- [ ] Resolve or downgrade the 30 developer notes marked `BeforeNextRelease`. Half of them are in
  `Hoare` and `Hoare2`.
- [ ] Look through the developer notes with no urgency (about 85), and give each one an urgency or
  delete it.
- [ ] Settle the AI statement, and put a version of it in the Prefaces (issue #249) **(blocker)**.
  `CONTRIBUTING.md` promises that no prose is AI-generated, but the `HL` Preface is labeled "largely
  proposed by Claude," and a solution in `IndProp` is labeled "Claude-generated."
- [ ] Rewrite the "for self study" instructions in the Prefaces. They tell readers to clone the repo
  and run `make`; they should point to the zip files instead.
- [ ] Replace `ALPHA-TESTERS.md`, which all three Prefaces and the README mention, with something
  for the general public.
- [ ] Finish the Credits **(blocker)**: acknowledge other funding (there is a note about this), fix
  "Roqc," and ask everyone listed to confirm their name and role. Decide whether to add people who
  have commits but are not listed, including Potato Hatsue, Cheng Zhang, Cauli Ziani, Robert Rand,
  and Axel Sorenson.
- [ ] Proofread the `HL` Preface, which has at least two typos ("sublangage" and "volme").
- [ ] Decide what to do about references between volumes, which are not links yet (issue #391).

## Repo and community

- [ ] Decide whether `old/`, `extras/`, `details-candidates.md`, and the `LFDraft` entries in
  `lakefile.toml` should stay in the public repo.
- [ ] Bring `CONTRIBUTING.md` up to date for outside contributors.
- [ ] Choose a public place for questions (probably a channel on the Lean Zulip) and for error
  reports (GitHub issues, with a template), and link to both from the web site.
- [ ] Write a page for instructors: the variants, autograding, exams, and how to get in touch.
- [ ] Ask two or three people who have never seen the project to install it and work through
  _Basics_, on macOS, Windows, and Linux.

## Announcements

- [ ] Write one short announcement that says what SFL is, how it relates to the Rocq version (which
  is not going away), what is ready, what is coming, and how to help. Adapt it for each venue.
- [ ] Tell all SFL contributors and the Rocq SF volume authors in advance.
- [ ] Lean Zulip
- [ ] Rocq community (Rocq Zulip or Discourse, Coq-Club)
- [ ] TYPES mailing list (`types-announce`)
- [ ] SF mailing list and instructors known to use SF
- [ ] SIGPLAN channels
- [ ] Social media and personal web pages
- [ ] Ask for SFL to be added to the Lean community's lists of learning resources.

# Part 2: Every release

## Prepare

- [ ] Agree on the chapters to include, and update `scripts/release_chapters.json`.
- [ ] Close or postpone every issue in the release milestone.
- [ ] Resolve or downgrade all `NOW` and `BeforeNextRelease` notes.
- [ ] Decide whether to update Lean, Verso, and Batteries.
- [ ] In `lakefile.toml`, update `version`, `weak.sfl.version`, and `weak.sfl.year`. (The year is
  still 2026.)
- [ ] Update the Credits, the copyright years in `NOTICE`, and the README.
- [ ] Write release notes, listing any changes that affect instructors (renamed or renumbered
  exercises, new or removed chapters).

## Build and check

- [ ] Check that CI passes on `main`, and freeze merges until the release is tagged.
- [ ] Run `make style` and `make grading-check`.
- [ ] Run `make release` from a clean checkout.
- [ ] Unpack each zip file in a new directory, build it, and open it in VS Code.
- [ ] Check that the zip files contain `LICENSE` and `NOTICE` and no solutions or developer notes.
- [ ] Look through the HTML for every volume, on a laptop and a phone: images, navigation, search,
  version number, and citation.
- [ ] Run a link checker on the HTML.

## Publish

- [ ] Publish as a beta, and look at it on the real server.
- [ ] Publish the release, and update the `-current` links.
- [ ] Check the landing page, one page of each volume, every download link, and an old Rocq URL.
- [ ] Tag the commit `v<version>`, push the tag, and create the GitHub release.
- [ ] Update the CIS 5000 page if the course is running.

## Afterward

- [ ] Send the announcements.
- [ ] Watch Zulip and GitHub issues closely for the first week, and be ready to make a quick bug-fix
  release.
- [ ] Move postponed issues to the next milestone.
- [ ] Update this checklist with whatever went wrong.
