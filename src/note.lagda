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

\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{CMU Serif}
\setmathfont{XITS Math}

\usepackage{newunicodechar}
\newunicodechar{◆}{\ensuremath{⬩}}
\newunicodechar{ƛ}{\ensuremath{\bar{λ}}}
\newunicodechar{⊢}{\ensuremath{⊢}}
\newunicodechar{≡}{\ensuremath{≡}}
\newunicodechar{∷}{\ensuremath{∷}}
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

%\usepackage{commonunicode}
\usepackage{agda}
\AgdaNoSpaceAroundCode{}

\definecolor{AgdaKeyword}      {named}{ACMPurple}

\definecolor{AgdaInductiveConstructor}  {named}{ACMGreen}
\definecolor{AgdaCoinductiveConstructor}{named}{ACMGreen}
\definecolor{AgdaDatatype}              {named}{ACMDarkBlue}
\definecolor{AgdaField}                 {named}{ACMRed}
\definecolor{AgdaFunction}              {named}{ACMDarkBlue}
\definecolor{AgdaPostulate}             {named}{ACMDarkBlue}
\definecolor{AgdaPrimitive}             {named}{ACMDarkBlue}
\definecolor{AgdaRecord}                {named}{ACMDarkBlue}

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
  École normale supérieure -- PSL,
  Paris, France \\
  \email{julien.marquet@ens.fr}
}

\begin{document}

\maketitle

\begin{code}[hide]
module note where
open import OpsNotation
\end{code}

We study a little-explored approach in the formal definition of type theory:
using inductive-inductive types, we engineer a definition such that terms are
automatically well-scoped but not necessarily well-typed. We define
substitutions as inductive symbols together with functions that describe their
action on syntactic objects. With these definitions, simple equations about
syntactic operations hold definitionally.

Our approach is a middle-ground between intrinsic
\citep{Danielsson06,Chapman09,McBride10} and extrinsic
\citep{logrelmltt,martinlofalacoq} representations of syntaxes. Our
formulation is more syntactic and less categorically minded than QIITs
\citep{ttintt,Kaposi/thesis} as we have a reserved type of variables
and substitutions are implicit.

On top of this untyped syntax, we define conversion and typing derivations. We
prove admissibility of substitutions. Thanks to the structural recursion
schemes of the underlying data types, and to the many definitional equations
that our definitions satisfy, our proofs are straightforward.

All of this work is formalized in Agda~\citep{Agda}. Below, our code excerpts
are also written in Agda. Our sources are avialable online\footnote{\url{https://github.com/thejohncrafter/TYPES26}}.

\begin{code}[hide]
module Scope01 where
\end{code}

\paragraph{Inductive-Inductive Definitions of Dependent Types}
We define contexts, variables, types an terms by induction-induction.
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

\begin{code}[hide]
module Scope02 where
  open import TT.Syntax using (Ctx; Var; Typ; Trm; _,_; Π; U; E; z; s; `; ƛ; ·)
  variable
    Γ : Ctx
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
on the syntax:
\begin{itemize}
  \item{} contexts
    \AgdaGeneralizable{Γ}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Ctx}
    are mapped to
    \AgdaGeneralizable{Γ}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Ctx}
  \item{} variables
    \AgdaGeneralizable{v}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Var}\AgdaSpace{}\AgdaGeneralizable{Γ}
    are mapped to
    \AgdaGeneralizable{v}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Var}\AgdaSpace{}\AgdaSymbol{(}\AgdaGeneralizable{Γ}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)}
  \item{} types \AgdaGeneralizable{A}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Typ}\AgdaSpace{}\AgdaGeneralizable{Γ}
    are mapped to
    \AgdaGeneralizable{A}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Typ}\AgdaSpace{}\AgdaSymbol{(}\AgdaGeneralizable{Γ}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)}
  \item{} terms \AgdaGeneralizable{t}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Trm}\AgdaSpace{}\AgdaGeneralizable{Γ}
    are mapped to
    \AgdaGeneralizable{t}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Trm}\AgdaSpace{}\AgdaSymbol{(}\AgdaGeneralizable{Γ}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaBound{σ}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}\AgdaSymbol{)}
\end{itemize}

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
For substitutions and rewritings, similar equations hold.

\begin{code}[hide]
module Scope03 where
  open import TT.Syntax
\end{code}

\paragraph{Conversion and Typing.}
We define conversion and typing mutually. Our definition is paranoid
\citep{winterhalterphd} and conversion judgements require that their sujects
are well typed. We choose paranoia over economy as we want to make it easy to
destructure our definitions by induction.

We represent conversion for types and terms by the two following data types
\begin{AgdaSuppressSpace}
\begin{code}
  data _⊢_≡_   : (Γ : Ctx) (A B : Typ Γ) → Set
  data _⊢_≡_∷_ : (Γ : Ctx) (t u : Trm Γ) (A : Typ Γ) → Set
\end{code}
\begin{code}[hide]
  data _⊢_≡_ where
  data _⊢_≡_∷_ where
\end{code}
\end{AgdaSuppressSpace}
We populate these data types with constructors for the the generators $β$ and
$η$ of conversion for terms, and with constructors for reflexive, symmetric,
transitive and congruence closure.

The definition of constructors for congruence closure is where we need
rewritings. When
\AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaDatatype{⊢}}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaOperator{\AgdaDatatype{≡1T}}\AgdaSpace{}\AgdaBound{B},
and
\AgdaBound{F}\AgdaSpace{}\AgdaSymbol{:}\AgdaSpace{}\AgdaDatatype{Typ}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{A}\AgdaOperator{)}
we want to say that
\AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaDatatype{⊢}}\AgdaSpace{}\AgdaInductiveConstructor{Π}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaBound{F}\AgdaSpace{}\AgdaOperator{\AgdaDatatype{≡1T}}\AgdaSpace{}\AgdaInductiveConstructor{Π}\AgdaSpace{}\AgdaBound{B}\AgdaSpace{}\smash{\fbox{\AgdaOperator{?}}}
where
\smash{\fbox{\AgdaOperator{?}\AgdaSpace{}\AgdaOperator{:}\AgdaSpace{}\AgdaDatatype{Typ}\AgdaSpace{}\AgdaSymbol{(}\AgdaBound{Γ}\AgdaSpace{}\AgdaOperator{\AgdaInductiveConstructor{,}}\AgdaSpace{}\AgdaBound{B}\AgdaOperator{)}}}
clearly has to be something like \AgdaGeneralizable{F} but cannot be
literally \AgdaGeneralizable{F}. Rewritings allow to fill that hole
with
\AgdaBound{F}\AgdaSpace{}\AgdaOperator{\AgdaField{[}}\AgdaSpace{}\AgdaInductiveConstructor{rew}\AgdaSpace{}\AgdaBound{A}\AgdaSpace{}\AgdaBound{B}\AgdaSpace{}\AgdaOperator{\AgdaField{]}}.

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
which respectively denote the well-formedness of contexts, the well-formedness
of a type in a context, and the typing of a term by a type in a context.
We do not have a judgement for variables, because in our presentation variables
are fibered ---~and not indexed~--- over types.

\paragraph{Telescopes.}
In order to prove the admissibility of substitutions, we introduce telescopes,
represented as a data structure that relates two context when one is an
iterated weakening of the other. This structure is necessary to prove results
about the interaction of the different syntactic operations with each other.
In particular we use them to prove the commutation of substitutions, among
other lemmas necessary to prove the admissibility of substitutions.

\paragraph{Admissibility of substitutions.}
Once these lemmas are proven, we can prove the admissibility of substitutions
simply by induction over the typing derivations. Because we defined all our
data as inductive types, and because of the good definitional behavior of our
data, the proof is straightforward. In the code below, the notation
\AgdaGeneralizable{Γ}\AgdaSpace{}\AgdaOperator{\AgdaDatatype{⊢}}\AgdaSpace{}\AgdaGeneralizable{σ}\AgdaSpace{}\AgdaOperator{\AgdaDatatype{∷sub}}
means that \AgdaGeneralizable{σ} is a well-formed substitution in
context~\AgdaGeneralizable{Γ}.
\begin{AgdaSuppressSpace}
\begin{code}[hide]
module Scope04 where
  open import TT.Syntax
  open import TT.Typing
  import TT.Admissibility
  variable
    Γ : Ctx
    A : Typ Γ
    t : Trm Γ
    σ : Sub Γ
\end{code}
\begin{code}
  sub-ctx-typing : Γ ⊢ → Γ ⊢ σ ∷sub → Γ [ σ ] ⊢
  sub-typ-typing : Γ ⊢ A → Γ ⊢ σ ∷sub → Γ [ σ ] ⊢ A [ σ ]
  sub-trm-typing : Γ ⊢ t ∷ A → Γ ⊢ σ ∷sub → Γ [ σ ] ⊢ t [ σ ] ∷ A [ σ ]
\end{code}
\begin{code}[hide]
  sub-ctx-typing = TT.Admissibility.sub-ctx-typing
  sub-typ-typing = TT.Admissibility.sub-typ-typing
  sub-trm-typing = TT.Admissibility.sub-trm-typing
\end{code}
\end{AgdaSuppressSpace}

\bibliography{bibliography}

\end{document}

