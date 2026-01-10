\documentclass{easychair}
\usepackage{geometry}

\usepackage{natbib}
\bibliographystyle{ACM-Reference-Format}

\usepackage{amsmath}
\usepackage{amsthm}
\usepackage{keytheorems}
\usepackage{quiver}
\usepackage{faktor}

\usepackage{enumitem}
\usepackage{parskip}

\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{CMU Serif}
\setmathfont{XITS Math}

\usepackage{newunicodechar}
\newunicodechar{◆}{\ensuremath{⬩}}
\newunicodechar{ƛ}{\ensuremath{\bar{λ}}}
\newunicodechar{⊢}{\ensuremath{⊢}}
\newunicodechar{≡}{\ensuremath{≡}}
\newunicodechar{₁}{\ensuremath{{}_1}}
\newunicodechar{₂}{\ensuremath{{}_2}}

\usepackage[prologue]{xcolor}
\definecolor[named]{ACMBlue}{cmyk}{1,0.1,0,0.1}
\definecolor[named]{ACMYellow}{cmyk}{0,0.16,1,0}
\definecolor[named]{ACMOrange}{cmyk}{0,0.42,1,0.01}
\definecolor[named]{ACMRed}{cmyk}{0,0.90,0.86,0}
\definecolor[named]{ACMLightBlue}{cmyk}{0.49,0.01,0,0}
\definecolor[named]{ACMGreen}{cmyk}{0.20,0,1,0.19}
\definecolor[named]{ACMPurple}{cmyk}{0.55,1,0,0.15}
\definecolor[named]{ACMDarkBlue}{cmyk}{1,0.58,0,0.21}

\usepackage{hyperref}
\hypersetup{colorlinks,
  linkcolor=ACMPurple,
  citecolor=ACMPurple,
  urlcolor=ACMDarkBlue,
  filecolor=ACMDarkBlue}
\usepackage{cleveref}

%\usepackage{commonunicode}
\usepackage{agda}

\setlist{nosep,topsep=-1\parskip,label={---}}
\setlist[enumerate]{nosep, label={(\roman*)}}

\numberwithin{equation}{section}

\newkeytheoremstyle{mystyle}{
  inherit-style=definition,
  leftmargin=12pt,
  rightmargin=12pt,
}

\newkeytheorem{theorem}[
  style=mystyle,
  numberwithin=section,
]
\newkeytheorem{lemma}[
  style=mystyle,
  sibling=theorem,
]
\newkeytheorem{proposition}[
  style=mystyle,
  sibling=theorem,
]
\newkeytheorem{definition}[
  style=mystyle,
  sibling=theorem,
]
\newkeytheorem{construction}[
  style=mystyle,
  sibling=theorem,
  refname={Construction,Constructions},
]
\newkeytheorem{notation}[
  style=mystyle,
  sibling=theorem,
]
\newkeytheorem{axiom}[
  style=mystyle,
  sibling=theorem,
]
\newkeytheorem{remark}[
  style=mystyle,
  sibling=theorem,
]
\newkeytheorem{slogan}[
  style=mystyle,
  sibling=theorem,
  refname={Slogan,Slogans},
]

\title{Induction-Induction for Intrinsically Well-Scoped Syntaxes}
\titlerunning{Induction-Induction for Intrinsically Well-Scoped Syntaxes}
\author{Julien Marquet-Wagner}
\authorrunning{Marquet-Wagner}
\institute{
  ENS-PSL,
  Paris, France \\
  \email{julien.marquet@ens.psl.eu}
}

\begin{document}

\maketitle

\begin{abstract}
  We study a little-explored approach in the formal definition of type theory:
  using inductive-inductive types, we engineer a definition such that terms are
  automatically well-scoped but not necessarily well-typed. We define extrinsic
  substitutions as inductive objects together with functions that describe
  their action on syntactic objects. With these definitions, simple equations
  about syntactic operations hold definitionally.

  Our approach strikes a balance between fully-intrinsic and fully-extrinsic
  representations: we require little administrative work but still obtain
  definitions that can be encoded without additional metatheoretical
  assumptions.

  On top of this untyped syntax, we define conversion and typing derivations.
  We prove admissibility of substitutions. Thanks to the structural recursion
  schemes of the underlying data types, and to the many definitional equations
  that our definitions satisfy, our proofs are straightforward.
\end{abstract}

\begin{code}[hide]
module note where

open import OpsNotation
\end{code}

\section{Introduction}

As advocated by Chapman, ``type theory should eat itself''~\citep{Chapman09}.
Type theory, in its dependent incarnations as initially developed by
\citet{MartinLof98}, should be able to handle all of constructive mathematics,
including and especially its own metatheory. The benefits of showing that type
theory can indeed ``eat itself'' go beyond the intellectual satisfaction of
having a self-justifying framework in which to do mathematics (within the
limits of consistency, of course). Since dependent type theory may also be used
as foundations for programming languages, self-representation of type theory
leads to self-hosted type-checkers \citep{logrelmltt,martinlofalacoq},
compilers \citep{CertiCoq}, and metaprogramming tools \citep{MetaCoq} for
dependent programming languages.

In recent years, \emph{Quotient Inductive-Inductive
Types} \citep{constructingqiit} have been shown to be able to represent type
theory in type theory itself \citep{ttintt,Kaposi/thesis}. This approach
has the benefit of being close to categorical treatments of type theory, at the
cost of departing from the usual syntactic structure of type theory: there is
no reserved sort of variables, and substitutions are explicit in the syntax.
This means QIITs are not the end of the story: in order to write some program
that manipulates terms of type theory, we want something that is closer to the
usual kind of definition with contexts, types, variables and terms.

Not only should type theory be able to represent itself, but it should be able
to do so in an idiomatic way. \citet{Danielsson06},
\citet{Chapman09} and \citet{McBride10} each expose a dependent
type theory (close to Martin-Löf's) for which they give a represention such
that it is impossible to write ill-typed terms.
However, their approaches rely on forms of induction-recursion which aren't
well understood.
This means it is unclear how to manipulate these representations (by, say,
induction or pattern matching) in order to get the practical applications
we mentioned earlier.

In this paper, we develop an alternate approach. This starts by a compromise:
we don't represent well-typed terms, only well-scoped terms. Then, to get a
typed syntax, we define typing judgements. This approach is close to, but
slightly more refined than, the usual technique of first defining raw terms and
then constraining these raw terms using predicates. Well-scoped terms can be
defined using only induction-induction. Then, the syntactic operations that
come with the theory can be represented as inductive types of symbols together
with functions that describe the actions of these symbols on the syntax. We
prove a handful of lemmas about syntactic operations of weakenings,
substitutions and rewritings, and show the admissibility of substitutions. The
resulting treatment is pretty straightforward: we define our syntactic
operations by structural induction on the relevant objects, and our results
essentially follow by induction on syntax and typing judgements.

We formalized our work in Agda~\citep{norell2009}, and our code excerpts are
also written in Agda.

\section{Inductive-Inductive Definitions of Dependent Types}

\begin{code}[hide]
module Scope01 where
\end{code}

\paragraph{A simple example.}
In dependent type theory, contexts contain types and types contain data that
needs to be defined within a context. To represent this formally, we need to
define at the same time a type \AgdaDatatype{Ctx} and a type
\AgdaDatatype{Trm}.
\newline
\begin{minipage}{0.4\textwidth}
\begin{code}
  data Ctx : Set
\end{code}
\end{minipage}
\begin{minipage}{0.6\textwidth}
\begin{code}
  data Typ : Ctx → Set
\end{code}
\end{minipage}
Induction-Induction is a general scheme of definition that allows to mutually
define both an index type and a family of types over that index. Agda natively
supports Induction-Induction. We can define \AgdaDatatype{Ctx} and
\AgdaDatatype{Typ}.
\newline
\begin{minipage}{0.4\textwidth}
\begin{code}
  data Ctx where
    ◆ : Ctx
    _,_ : (Γ : Ctx) (A : Typ Γ) → Ctx
\end{code}
\end{minipage}
\begin{minipage}{0.6\textwidth}
\begin{code}[hide]
  variable
    Γ : Ctx
\end{code}
\begin{code}
  data Typ where
    Π : (A : Typ Γ) (F : Typ (Γ , A)) → Typ Γ
    * : Typ Γ
\end{code}
\end{minipage}

\begin{code}[hide]
module Scope02 where
\end{code}

\paragraph{An extension of the example.}
In our work, we extend the above definition to support contexts, variables,
types and terms.
\newline
\begin{minipage}{0.5\textwidth}
\begin{code}
  data Ctx : Set
  data Var : Ctx → Set
\end{code}
\end{minipage}
\begin{minipage}{0.5\textwidth}
\begin{code}
  data Typ : Ctx → Set
  data Trm : Ctx → Set
\end{code}
\end{minipage}
\begin{code}[hide]
  data Ctx where
  data Var where
  data Typ where
  data Trm where
\end{code}

Contexts can be either \AgdaInductiveConstructor{◆}, the empty context, or
\mbox{\AgdaGeneralizable{Γ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}},
the context that extends
\mbox{\AgdaBound{Γ}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Ctx}}
with a type
\mbox{\AgdaBound{A}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Typ}\AgdaSpace{}\AgdaGeneralizable{Γ}}.

Variables are essentially De Bruijn indices: in a context
\mbox{\AgdaGeneralizable{Γ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}},
the variable
\mbox{\AgdaInductiveConstructor{z}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Var}\AgdaSpace{}\AgdaSymbol{(}\AgdaGeneralizable{Γ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaGeneralizable{A}\AgdaSymbol{)}}
references the top of the context, an when
\mbox{\AgdaBound{v}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Var}\AgdaSpace{}\AgdaGeneralizable{Γ}}
the variable
\mbox{\AgdaInductiveConstructor{s}\AgdaSpace{}\AgdaBound{v}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Var}\AgdaSpace{}\AgdaSymbol{(}\AgdaGeneralizable{Γ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaGeneralizable{A}\AgdaSymbol{)}}
references what \AgdaBound{v} references.

Types consitute a minimal dependent type theory with one universe, with product
type
\mbox{\AgdaInductiveConstructor{Π}\AgdaSpace{}\AgdaGeneralizable{A}\AgdaSpace{}\AgdaGeneralizable{F}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Typ}\AgdaSpace{}\AgdaGeneralizable{Γ}},
universe
\mbox{\AgdaInductiveConstructor{U}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Typ}\AgdaSpace{}\AgdaGeneralizable{Γ}}
and decoding operator
\mbox{\AgdaInductiveConstructor{E}\AgdaSpace{}\AgdaGeneralizable{t}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Typ}\AgdaSpace{}\AgdaGeneralizable{Γ}}.

Terms, besides the
\mbox{\AgdaInductiveConstructor{`}\AgdaSpace{}\AgdaGeneralizable{v}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Trm}\AgdaSpace{}\AgdaGeneralizable{Γ}}
that come from variables
\mbox{\AgdaGeneralizable{v}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Var}\AgdaSpace{}\AgdaGeneralizable{Γ}},
are lambda abstractions
\mbox{\AgdaInductiveConstructor{ƛ}\AgdaSpace{}\AgdaGeneralizable{A}\AgdaSpace{}\AgdaGeneralizable{F}\AgdaSpace{}\AgdaGeneralizable{f}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Trm}\AgdaSpace{}\AgdaGeneralizable{Γ}}
and function applications
\mbox{\AgdaInductiveConstructor{·}\AgdaSpace{}\AgdaGeneralizable{A}\AgdaSpace{}\AgdaGeneralizable{F}\AgdaSpace{}\AgdaGeneralizable{f}\AgdaSpace{}\AgdaGeneralizable{B}\AgdaSpace{}\AgdaGeneralizable{t}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Trm}\AgdaSpace{}\AgdaGeneralizable{Γ}}.
In function application, \AgdaGeneralizable{B} is meant to be the type of the
argument~\AgdaGeneralizable{t}. Of course, for the term to be well-typed, this
type has to be definitionaly equal to~\AgdaGeneralizable{A}. But, since for the
moment we are only defining well-scoped but not well-typed syntax, we give more
freedom to our system.

\section{Syntactic Operations}

\begin{code}[hide]
module Scope03 where
  open import TT.Syntax
\end{code}

\paragraph{Weakenings, Substitutions and Rewritings.}
With our definition of the scoped syntax now available, we can define three
kinds of syntactic operations : weakenings, substitutions, and rewritings.
\begin{center}
  \begin{tabular}{lll}
    & \textit{map\ldots} & \textit{to\ldots} \\
    weakenings & $Γ,Δ$ & $Γ,A,Δ$ \\
    substitutions & $Γ,A,Δ$ & $Γ,Δ$ \\
    rewritings & $Γ,A,Δ$ & $Γ,B,Δ$
  \end{tabular}
\end{center}
Formally, we have three families of types -- operator symbols -- together
with interpretation functions which are all denoted \AgdaOperator{\AgdaField{\AgdaUnderscore{}[\AgdaUnderscore{}]}}.
When \AgdaGeneralizable{σ} is an operation
\begin{itemize}
  \item For a context \mbox{\AgdaBound{Γ}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Ctx}},
    \mbox{\AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Ctx}}
  \item For a type \mbox{\AgdaBound{A}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Typ}\AgdaSpace{}\AgdaGeneralizable{Γ}},
    \mbox{\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Typ}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)}}
  \item For a term \mbox{\AgdaBound{t}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Trm}\AgdaSpace{}\AgdaGeneralizable{Γ}},
    \mbox{\AgdaBound{t}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Trm}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)}}
  \item For variables \mbox{\AgdaBound{v}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Var}\AgdaSpace{}\AgdaGeneralizable{Γ}},
    \mbox{\AgdaBound{t}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}}
    is also defined but its type depends on the specific kind of operation that \AgdaGeneralizable{σ} is:
    weakenings and rewritings map variables to variables, but substitutions may map variables to either
    variables or terms.
\end{itemize}
Note that we index the types of symbols just by the source context, but not by
the target context. In our setting, syntactic operators should not be thought
of as arrows of the category of contexts, but really as symbols that have an
action on contexts.

\begin{code}[hide]
module Scope04 where
  open import TT.Syntax using (Ctx; Var; Typ; Trm; _,_; Π; U; E; z; s; `; ƛ; ·)
  variable
    Γ : Ctx
\end{code}

\paragraph{Equations that hold by definition.}
This construction that proceeds from symbols to actions makes it possible to
define syntactic operations such that most equations hold definitionally. The
simplest operation, weakening, is inductively defined as a base symbol
\AgdaInductiveConstructor{wkn}\AgdaSpace{}\AgdaGeneralizable{A} which takes the
context \AgdaGeneralizable{Γ} to the context
\AgdaGeneralizable{Γ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaGeneralizable{A},
and an inductive constructor
\AgdaOperator{\AgdaInductiveConstructor{\AgdaUnderscore{},\AgdaUnderscore{}}}
that takes symbols under binders
\begin{code}
  data Wkn : Ctx → Set where
    wkn : (A : Typ Γ) → Wkn Γ
    _,_ : (σ : Wkn Γ) (A : Typ Γ) → Wkn (Γ , A)
\end{code}
and the following equations are the definition of the action of a
\AgdaGeneralizable{σ}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Wkn}\AgdaSpace{}\AgdaGeneralizable{Γ}
on the context \AgdaGeneralizable{Γ}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Ctx},
on variables \AgdaDatatype{Var}\AgdaSpace{}\AgdaGeneralizable{Γ},
on types \AgdaDatatype{Typ}\AgdaSpace{}\AgdaGeneralizable{Γ},
and on terms \AgdaDatatype{Trm}\AgdaSpace{}\AgdaGeneralizable{Γ}

\begin{center}
  \begin{tabular}{llcl@{\hskip 5em}llcl}
    % Γ [ wkn A ] = Γ , A
      \AgdaBound{Γ}
    & \AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaInductiveConstructor{wkn}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}
    & \AgdaSymbol{=}
    & \AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}
    % v [ wkn A ] = s v
    & \AgdaBound{v}
    & \AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaInductiveConstructor{wkn}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}
    & \AgdaSymbol{=}
    & \AgdaInductiveConstructor{s}\AgdaSpace{}\AgdaBound{v} \\
    % Γ , A [ σ , A ] = Γ [ σ ] , A [ σ ]
      \AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}
    & \AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}
    & \AgdaSymbol{=}
    & \AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}
    % z [ σ , A ] = z
    & \AgdaInductiveConstructor{z}
    & \AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}
    & \AgdaSymbol{=}
    & \AgdaInductiveConstructor{z} \\
    % (empty)
    &
    & 
    &
    % s v [ σ , A  ] = s (v [ σ ])
    & \AgdaInductiveConstructor{s}\AgdaSpace{}\AgdaBound{v}
    & \AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}
    & \AgdaSymbol{=}
    & \AgdaInductiveConstructor{s}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{v}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)} \\
  \end{tabular}

  \begin{tabular}{lccl}
    % Π A F [ σ ] = Π (A [ σ ]) (F [ σ , A ])
      \AgdaInductiveConstructor{Π}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaBound{F}
    &  \AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}
    & \AgdaSymbol{=}
    & \AgdaInductiveConstructor{Π}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{F}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)} \\
    % U [ σ ] = U
     \AgdaInductiveConstructor{U}
    & \AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}
    & \AgdaSymbol{=}
    & \AgdaInductiveConstructor{U} \\
    % E t [ σ ] = E (t [ σ ])
      \AgdaInductiveConstructor{E}\AgdaSpace{}\AgdaBound{t}
    & \AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}
    & \AgdaSymbol{=}
    & \AgdaInductiveConstructor{E}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{t}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)} \\
    \\
    % ` A v [ σ ] = ` (A [ σ ]) (v [ σ ])
      \AgdaInductiveConstructor{`}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaBound{v}
    & \AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}
    & \AgdaSymbol{=}
    & \AgdaInductiveConstructor{`}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{v}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)} \\
    % ƛ A F f [ σ ] = ƛ (A [ σ ]) (F [ σ , A ]) (f [ σ , A ])
      \AgdaInductiveConstructor{ƛ}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaBound{F}\AgdaSpace{}\AgdaBound{f}
    & \AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}
    & \AgdaSymbol{=}
    & \AgdaInductiveConstructor{ƛ}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{F}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{f}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)} \\
    % · A F f B t [ σ ] = · (A [ σ ]) (F [ σ , A ]) (f [ σ ]) (B [ σ ]) (t [ σ ])
      \AgdaInductiveConstructor{·}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaBound{F}\AgdaSpace{}\AgdaBound{f}\AgdaSpace{}\AgdaBound{B}\AgdaSpace{}\AgdaBound{t}
    & \AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}
    & \AgdaSymbol{=}
    & \AgdaInductiveConstructor{·}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{F}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{f}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{B}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{t}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)} \\
  \end{tabular}
\end{center}
For substitutions and weakenings, similar equations hold.

\paragraph{McBride's Kit.}
The three kinds of syntactic operations we define --~weakenings, substitutions
and rewritings~-- all share similar features that can be generalized. Notice
how in particular, in the definition above, nontrivial computations only occur
at contexts and variables, while symbols just traverse types and terms.
\Citet{mcbridekit} introduces \emph{kits} which are meant to capture different
kinds of syntax traversals. In ongoing work, recast the notion of kit in our
setting an obtain a more compact definition of our syntactic operations.

\section{Conversion and Typing}

\begin{code}[hide]
module Scope05 where
  open import TT.Syntax
\end{code}

\paragraph{Conversion.}
To define conversion, we start by defining elementary conversion which we
simply choose to be true.
\begin{AgdaSuppressSpace}
\begin{code}
  data _⊢_≡0T_ : (Γ : Ctx) (A B : Typ Γ) → Set
  data _⊢_≡0t_ : (Γ : Ctx) (t u : Trm Γ) → Set
\end{code}
\begin{code}[hide]
  data _⊢_≡0T_ where
  data _⊢_≡0t_ where
\end{code}
\end{AgdaSuppressSpace}
\AgdaOperator{\AgdaDatatype{\AgdaUnderscore{}⊢\AgdaUnderscore{}≡0t\AgdaUnderscore{}}}
represents elementary conversion of terms: $β$ and $η$.
\AgdaOperator{\AgdaDatatype{\AgdaUnderscore{}⊢\AgdaUnderscore{}≡0T\AgdaUnderscore{}}}
represents elementary conversion of types: since our theory is so small, it is
empty, but if for instance we had codes for types in the universe
\AgdaInductiveConstructor{U}, we would state the associated equations there.

We then take the congruence closure of these relations. This is where
we need rewritings. When
\AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaDatatype{⊢}}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaDatatype{≡1T}}\AgdaSpace{}\AgdaBound{B},
and
\AgdaBound{F}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Typ}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}\AgdaOperator{)}
we want to say that
\AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaDatatype{⊢}}\AgdaSpace{}\AgdaInductiveConstructor{Π}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaBound{F}\AgdaSpace{}\AgdaOperator{\AgdaDatatype{≡1T}}\AgdaSpace{}\AgdaInductiveConstructor{Π}\AgdaSpace{}\AgdaBound{B}\AgdaSpace{}\smash{\fbox{\AgdaOperator{?}}}
where
\smash{\fbox{\AgdaOperator{?}\AgdaSpace{}\AgdaOperator{:}\AgdaSpace{}\AgdaDatatype{Typ}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{B}\AgdaOperator{)}}}
clearly has to be something like \AgdaGeneralizable{F} but can't be literally
\AgdaGeneralizable{F}. Rewritings allow to fill that hole with
\AgdaBound{F}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaInductiveConstructor{rew}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaBound{B}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}.

Finally, we take the reflexive transitive and symmetric closure of these
operators.

\paragraph{Typing.}
We can finally define typing judgements
\begin{AgdaSuppressSpace}
\begin{code}
  data _⊢ : (Γ : Ctx) → Set
  data _⊢_ : (Γ : Ctx) (A : Typ Γ) → Set
  data _⊢_∷_ : (Γ : Ctx) (t : Trm Γ) (A : Typ Γ) → Set
\end{code}
\begin{code}[hide]
  data _⊢ where
  data _⊢_ where
  data _⊢_∷_ where
\end{code}
\end{AgdaSuppressSpace}

These judgments have two special features that are specific to our presentation
of type theory. First, in the typing rule for application
\AgdaInductiveConstructor{·}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaBound{F}\AgdaSpace{}\AgdaBound{f}\AgdaSpace{}\AgdaBound{B}\AgdaSpace{}\AgdaBound{t},
we require that the type \AgdaGeneralizable{B} of the term
\AgdaGeneralizable{t} be convertible to the type \AgdaGeneralizable{A} of the
arguments of \AgdaGeneralizable{f}, instead of also asking that
\AgdaGeneralizable{t} be of type \AgdaGeneralizable{A}. This leaves some
freedom to the typing rule for application.

Second, our variables are not indexed over types: instead, they are fibered
over types. This means we have a function \AgdaFunction{var-typ} which maps
variables \mbox{\AgdaDatatype{Var}\AgdaSpace{}\AgdaGeneralizable{Γ}} to types
\mbox{\AgdaDatatype{Typ}\AgdaSpace{}\AgdaGeneralizable{Γ}}. Then, in the
definition of typing for terms, for
\mbox{\AgdaInductiveConstructor{`}\AgdaSpace{}\AgdaGeneralizable{A}\AgdaSpace{}\AgdaGeneralizable{v}},
require that \AgdaGeneralizable{A} be convertible to
\mbox{\AgdaFunction{var-typ}\AgdaSpace{}\AgdaGeneralizable{v}}.

\section{Admissibility of Substitutions}

We prove the admissibility of substitutions.

\paragraph{Telescopes.}
In order to prove the admissibility of substitutions, we introduce telescopes,
represented as a data structure that relates two context when one is an
iterated weakening of the other. This structure is necessary to prove results
about the interaction of the different syntactic operations with each other.

\paragraph{Admissibility of substitutions.}
Once these lemmas are proven, we can prove the admissibility of substitutions
simply by induction over the typing derivations. Because we defined all our
data as inductive types, and because of the good definitional behavior of our
data, the proof is straightforward.

\bibliography{bibliography}

\end{document}

