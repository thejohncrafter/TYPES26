
open import OpsNotation
open import HEq
open import Either

module TT.Syntax where

{- *** -}

data Ctx : Set
data Typ : Ctx → Set
data Trm : Ctx → Set
data Var : Ctx → Set

data Ctx where
  ◆ : Ctx
  _,_ : (Γ : Ctx) (A : Typ Γ) → Ctx

infixl 15 _,_

data Typ where
  Π : {Γ : Ctx} (A : Typ Γ) (F : Typ (Γ , A)) → Typ Γ
  U : {Γ : Ctx} → Typ Γ
  E : {Γ : Ctx} (t : Trm Γ) → Typ Γ

data Trm where
  ` : {Γ : Ctx} (A : Typ Γ) (v : Var Γ) → Trm Γ
  ƛ : {Γ : Ctx} (A : Typ Γ) (F : Typ (Γ , A)) (f : Trm (Γ , A)) → Trm Γ
  · : {Γ : Ctx} (A : Typ Γ) (F : Typ (Γ , A)) (f : Trm Γ) (B : Typ Γ) (t : Trm Γ) → Trm Γ

data Var where
  z : {Γ : Ctx} {A : Typ Γ} → Var (Γ , A)
  s : {Γ : Ctx} {A : Typ Γ} (v : Var Γ) → Var (Γ , A)

{- *** -}

data Wkn : Ctx → Set where
  wkn : {Γ : Ctx} (A : Typ Γ) → Wkn Γ
  _,_ : {Γ : Ctx} (σ : Wkn Γ) (A : Typ Γ) → Wkn (Γ , A)

wkn-ctx : (Γ : Ctx) (σ : Wkn Γ) → Ctx
wkn-typ : {Γ : Ctx} (A : Typ Γ) (σ : Wkn Γ) → Typ (wkn-ctx Γ σ)
wkn-trm : {Γ : Ctx} (t : Trm Γ) (σ : Wkn Γ) → Trm (wkn-ctx Γ σ)
wkn-var : {Γ : Ctx} (t : Var Γ) (σ : Wkn Γ) → Var (wkn-ctx Γ σ)

instance
  denote-wkn-ctx : OpNotation Ctx Wkn (λ _ _ → Ctx)
  _[_] ⦃ denote-wkn-ctx ⦄ Γ σ = wkn-ctx Γ σ
  denote-wkn-typ : {Γ : Ctx} → OpNotation (Typ Γ) (λ _ → Wkn Γ) (λ _ σ → Typ (Γ [ σ ]))
  _[_] ⦃ denote-wkn-typ ⦄ A σ = wkn-typ A σ
  denote-wkn-trm : {Γ : Ctx} → OpNotation (Trm Γ) (λ _ → Wkn Γ) (λ _ σ → Trm (Γ [ σ ]))
  _[_] ⦃ denote-wkn-trm ⦄ A σ = wkn-trm A σ
  denote-wkn-var : {Γ : Ctx} → OpNotation (Var Γ) (λ _ → Wkn Γ) (λ _ σ → Var (Γ [ σ ]))
  _[_] ⦃ denote-wkn-var ⦄ A σ = wkn-var A σ

{-# DISPLAY wkn-ctx Γ σ = Γ [ σ ] #-}
{-# DISPLAY wkn-typ A σ = A [ σ ] #-}
{-# DISPLAY wkn-trm t σ = t [ σ ] #-}
{-# DISPLAY wkn-var v σ = v [ σ ] #-}

wkn-var⊕trm : {Γ : Ctx} (x : Var Γ ⊕ Trm Γ) (σ : Wkn Γ) → Var (wkn-ctx Γ σ) ⊕ Trm (wkn-ctx Γ σ)
wkn-var⊕trm (inl v) σ = inl (v [ σ ])
wkn-var⊕trm (inr t) σ = inr (t [ σ ])

instance
  denote-wkn-var⊕trm : {Γ : Ctx} → OpNotation (Var Γ ⊕ Trm Γ) (λ _ → Wkn Γ) (λ _ σ → Var (Γ [ σ ]) ⊕ Trm (Γ [ σ ]))
  _[_] ⦃ denote-wkn-var⊕trm ⦄ x σ = wkn-var⊕trm x σ

{-# DISPLAY wkn-var⊕trm x σ = x [ σ ] #-}

wkn-ctx Γ       (wkn A) = Γ , A
wkn-ctx (Γ , A) (σ , A) = Γ [ σ ] , A [ σ ]

wkn-typ (Π A F) σ = Π (A [ σ ]) (F [ σ , A ])
wkn-typ U       σ = U
wkn-typ (E t)  σ = E (t [ σ ])

wkn-trm (` A v)       σ = ` (A [ σ ]) (v [ σ ])
wkn-trm (ƛ A F f)     σ = ƛ (A [ σ ]) (F [ σ , A ]) (f [ σ , A ])
wkn-trm (· A F f B t) σ = · (A [ σ ]) (F [ σ , A ]) (f [ σ ]) (B [ σ ]) (t [ σ ])

wkn-var v     (wkn A) = s v
wkn-var z     (σ , A) = z
wkn-var (s v) (σ , A) = s (v [ σ ])

{- *** -}

data Sub : Ctx → Set where
  sub : {Γ : Ctx} {A : Typ Γ} (t : Trm Γ) → Sub (Γ , A)
  _,_ : {Γ : Ctx} (σ : Sub Γ) (A : Typ Γ) → Sub (Γ , A)

sub-ctx : (Γ : Ctx) (σ : Sub Γ) → Ctx
sub-typ : {Γ : Ctx} (A : Typ Γ) (σ : Sub Γ) → Typ (sub-ctx Γ σ)
sub-trm : {Γ : Ctx} (t : Trm Γ) (σ : Sub Γ) → Trm (sub-ctx Γ σ)
sub-var : {Γ : Ctx} (t : Var Γ) (σ : Sub Γ) → Var (sub-ctx Γ σ) ⊕ Trm (sub-ctx Γ σ)

instance
  denote-sub-ctx : OpNotation Ctx Sub (λ _ _ → Ctx)
  _[_] ⦃ denote-sub-ctx ⦄ Γ σ = sub-ctx Γ σ
  denote-sub-typ : {Γ : Ctx} → OpNotation (Typ Γ) (λ _ → Sub Γ) (λ _ σ → Typ (Γ [ σ ]))
  _[_] ⦃ denote-sub-typ ⦄ A σ = sub-typ A σ
  denote-sub-trm : {Γ : Ctx} → OpNotation (Trm Γ) (λ _ → Sub Γ) (λ _ σ → Trm (Γ [ σ ]))
  _[_] ⦃ denote-sub-trm ⦄ A σ = sub-trm A σ
  denote-sub-var : {Γ : Ctx} → OpNotation (Var Γ) (λ _ → Sub Γ) (λ _ σ → Var (Γ [ σ ]) ⊕ Trm (Γ [ σ ]))
  _[_] ⦃ denote-sub-var ⦄ A σ = sub-var A σ

{-# DISPLAY sub-ctx Γ σ = Γ [ σ ] #-}
{-# DISPLAY sub-typ A σ = A [ σ ] #-}
{-# DISPLAY sub-trm t σ = t [ σ ] #-}
{-# DISPLAY sub-var v σ = v [ σ ] #-}

sub-var⊕trm : {Γ : Ctx} (x : Var Γ ⊕ Trm Γ) (σ : Sub Γ) → Var (sub-ctx Γ σ) ⊕ Trm (sub-ctx Γ σ)
sub-var⊕trm (inl v) σ = v [ σ ]
sub-var⊕trm (inr t) σ = inr (t [ σ ])

instance
  denote-sub-var⊕trm : {Γ : Ctx} → OpNotation (Var Γ ⊕ Trm Γ) (λ _ → Sub Γ) (λ _ σ → Var (Γ [ σ ]) ⊕ Trm (Γ [ σ ]))
  _[_] ⦃ denote-sub-var⊕trm ⦄ x σ = sub-var⊕trm x σ

{-# DISPLAY sub-var⊕trm x σ = x [ σ ] #-}

sub-ctx (Γ , A) (sub t) = Γ
sub-ctx (Γ , A) (σ , A) = Γ [ σ ] , A [ σ ]

sub-typ (Π A F) σ = Π (A [ σ ]) (F [ σ , A ])
sub-typ U       σ = U
sub-typ (E t)   σ = E (t [ σ ])

trm-of-var⊕trm : {Γ : Ctx} → Typ Γ → Var Γ ⊕ Trm Γ → Trm Γ
trm-of-var⊕trm A (inl w) = ` A w
trm-of-var⊕trm A (inr t) = t

sub-trm (` A v)       σ = trm-of-var⊕trm (A [ σ ]) (v [ σ ])
sub-trm (ƛ A F f)     σ = ƛ (A [ σ ]) (F [ σ , A ]) (f [ σ , A ])
sub-trm (· A F f B t) σ = · (A [ σ ]) (F [ σ , A ]) (f [ σ ]) (B [ σ ]) (t [ σ ])

sub-var z     (sub t) = inr t
sub-var (s v) (sub t) = inl v
sub-var z     (σ , A) = inl z
sub-var (s v) (σ , A) = v [ σ ] [ wkn (A [ σ ]) ]

{- *** -}

data Rew : Ctx → Set where
  rew : {Γ : Ctx} (A B : Typ Γ) → Rew (Γ , A)
  _,_ : {Γ : Ctx} (σ : Rew Γ) (A : Typ Γ) → Rew (Γ , A)

rew-ctx : (Γ : Ctx) (σ : Rew Γ) → Ctx
rew-typ : {Γ : Ctx} (A : Typ Γ) (σ : Rew Γ) → Typ (rew-ctx Γ σ)
rew-trm : {Γ : Ctx} (t : Trm Γ) (σ : Rew Γ) → Trm (rew-ctx Γ σ)
rew-var : {Γ : Ctx} (t : Var Γ) (σ : Rew Γ) → Var (rew-ctx Γ σ)

instance
  denote-rew-ctx : OpNotation Ctx Rew (λ _ _ → Ctx)
  _[_] ⦃ denote-rew-ctx ⦄ Γ σ = rew-ctx Γ σ
  denote-rew-typ : {Γ : Ctx} → OpNotation (Typ Γ) (λ _ → Rew Γ) (λ _ σ → Typ (Γ [ σ ]))
  _[_] ⦃ denote-rew-typ ⦄ A σ = rew-typ A σ
  denote-rew-trm : {Γ : Ctx} → OpNotation (Trm Γ) (λ _ → Rew Γ) (λ _ σ → Trm (Γ [ σ ]))
  _[_] ⦃ denote-rew-trm ⦄ A σ = rew-trm A σ
  denote-rew-var : {Γ : Ctx} → OpNotation (Var Γ) (λ _ → Rew Γ) (λ _ σ → Var (Γ [ σ ]))
  _[_] ⦃ denote-rew-var ⦄ A σ = rew-var A σ

{-# DISPLAY rew-ctx Γ σ = Γ [ σ ] #-}
{-# DISPLAY rew-typ A σ = A [ σ ] #-}
{-# DISPLAY rew-trm t σ = t [ σ ] #-}
{-# DISPLAY rew-var v σ = v [ σ ] #-}

rew-var⊕trm : {Γ : Ctx} (x : Var Γ ⊕ Trm Γ) (σ : Rew Γ) → Var (rew-ctx Γ σ) ⊕ Trm (rew-ctx Γ σ)
rew-var⊕trm (inl v) σ = inl (v [ σ ])
rew-var⊕trm (inr t) σ = inr (t [ σ ])

instance
  denote-rew-var⊕trm : {Γ : Ctx} → OpNotation (Var Γ ⊕ Trm Γ) (λ _ → Rew Γ) (λ _ σ → Var (Γ [ σ ]) ⊕ Trm (Γ [ σ ]))
  _[_] ⦃ denote-rew-var⊕trm ⦄ x σ = rew-var⊕trm x σ

{-# DISPLAY rew-var⊕trm x σ = x [ σ ] #-}

rew-ctx (Γ , A) (rew A B) = Γ , B
rew-ctx (Γ , A) (σ , A)   = Γ [ σ ] , A [ σ ]

rew-typ (Π A F) σ = Π (A [ σ ]) (F [ σ , A ])
rew-typ U       σ = U
rew-typ (E t)   σ = E (t [ σ ])

rew-trm (` A v)       σ = ` (A [ σ ]) (v [ σ ])
rew-trm (ƛ A F f)     σ = ƛ (A [ σ ]) (F [ σ , A ]) (f [ σ , A ])
rew-trm (· A F f B t) σ = · (A [ σ ]) (F [ σ , A ]) (f [ σ ]) (B [ σ ]) (t [ σ ])

rew-var z     (rew A B) = z
rew-var (s v) (rew A B) = s v
rew-var z     (σ , A)   = z
rew-var (s v) (σ , A)   = s (v [ σ ])

{- *** -}

var-typ : {Γ : Ctx} (v : Var Γ) → Typ Γ
var-typ (z {Γ} {A})   = A [ wkn A ]
var-typ (s {Γ} {A} v) = var-typ v [ wkn A ]
