import UltimateL_WoodinGHLarsonSliceSound

/-! Turning an induced relational slice into soundness for the actual
locView/globView forcing-code objects. Only its five atomic readouts matter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonOrdinalSymbols (w Pcode Bcode Ocode Rcode Digit : M.Domain) : Prop where
  p : M.mem Pcode w
  b : M.mem Bcode w
  o : M.mem Ocode w
  r : M.mem Rcode w
  digit : ∀ i m, M.mem i w → M.mem m w → ∃ t k, KPair_d M t i m ∧ M.mem k w ∧ Rd_entry_d t k Digit

structure GhLarsonAtomicView
    (w A P Q B τ Pcode Bcode Ocode Rcode Digit : M.Domain)
    (ReadAtom : M.Domain → M.Domain → M.Domain → Prop) : Prop where
  condSubset : M.MemberSubset P A
  boundName : ∀ p i m, GhLarsonNamePair τ p i m → M.mem i w ∧ M.mem m w
  condition : ∀ p, M.mem p A → (M.mem p P ↔ ReadAtom Pcode p p)
  denseIndex : ∀ i, M.mem i A → ((∃ C, Rd_entry_d i C B) ↔ ReadAtom Bcode i i)
  order : ∀ p q, M.mem p A → M.mem q A → (Rd_entry_d p q Q ↔ ReadAtom Ocode p q)
  row : ∀ i p C, M.mem i A → M.mem p A → Rd_entry_d i C B → (M.mem p C ↔ ReadAtom Rcode i p)
  value : ∀ p i m t k, M.mem p A → M.mem i w → M.mem m w →
    KPair_d M t i m → Rd_entry_d t k Digit → (GhLarsonNamePair τ p i m ↔ ReadAtom k p p)

include Z in
theorem gh_larson_sound_of_atomic_slice
    {w X A Y f P Q B τ P' Q' B' τ' E Pcode Bcode Ocode Rcode Digit : M.Domain}
    {Global Local : M.Domain → M.Domain → M.Domain → Prop}
    (sym : GhLarsonOrdinalSymbols (M:=M) w Pcode Bcode Ocode Rcode Digit)
    (globView : GhLarsonAtomicView (M:=M) w X P Q B τ Pcode Bcode Ocode Rcode Digit Global)
    (locView : GhLarsonAtomicView (M:=M) w A P' Q' B' τ' Pcode Bcode Ocode Rcode Digit Local)
    (fFn : Fn0_d A Y f) (onto : M.IsSetSurjectiveOnto J f A Y) (sub : M.MemberSubset Y X)
    (atom : ∀ k, M.mem k w → ∀ u v p q, Rd_entry_d u p f → Rd_entry_d v q f →
      (Global k p q ↔ Local k u v))
    (sound : ∀ G x, Fn0_d w w x → GhLarsonFilterOn P' Q' B' A G →
      GhLarsonValueOn w τ' G x → M.mem x E) :
    ∀ G x, Fn0_d w w x → GhLarsonFilterOn P Q B Y G → GhLarsonValueOn w τ G x → M.mem x E := by
  intro G x xf g vx
  have condition p a (pa : Rd_entry_d p a f) := (locView.condition p (fFn.bound_l pa).1).trans
    ((atom Pcode sym.p p p a a pa pa).symm.trans
      (globView.condition a (sub a (fFn.bound_l pa).2)).symm)
  have ordered p q a b (pa : Rd_entry_d p a f) (qb : Rd_entry_d q b f) :=
    (locView.order p q (fFn.bound_l pa).1 (fFn.bound_l qb).1).trans
      ((atom Ocode sym.o p q a b pa qb).symm.trans
        (globView.order a b (sub a (fFn.bound_l pa).2) (sub b (fFn.bound_l qb).2)).symm)
  have rows k a D' (ka : Rd_entry_d k a f) (dd : Rd_entry_d k D' B') :
      ∃ D, Rd_entry_d a D B ∧ ∀ p b, Rd_entry_d p b f → (M.mem p D' ↔ M.mem b D) := by
    have kb := (locView.denseIndex k (fFn.bound_l ka).1).mp ⟨D',dd⟩
    have ab := (atom Bcode sym.b k k a a ka ka).mpr kb
    obtain ⟨D,d⟩ := (globView.denseIndex a (sub a (fFn.bound_l ka).2)).mpr ab
    exact ⟨D,d,fun p b pb =>
      (locView.row k p D' (fFn.bound_l ka).1 (fFn.bound_l pb).1 dd).trans
        ((atom Rcode sym.r k p a b ka pb).symm.trans
          (globView.row a b D (sub a (fFn.bound_l ka).2) (sub b (fFn.bound_l pb).2) d).symm)⟩
  have digits p a i m (pa : Rd_entry_d p a f) :
      GhLarsonNamePair τ' p i m ↔ GhLarsonNamePair τ a i m := by
    have iff' (iw : M.mem i w) (mw : M.mem m w) :
        GhLarsonNamePair τ' p i m ↔ GhLarsonNamePair τ a i m := by
      obtain ⟨t,k,ti,kw,tk⟩ := sym.digit i m iw mw
      exact (locView.value p i m t k (fFn.bound_l pa).1 iw mw ti tk).trans
        ((atom k kw p p a a pa pa).symm.trans
          (globView.value a i m t k (sub a (fFn.bound_l pa).2) iw mw ti tk).symm)
    exact ⟨fun d => (iff' (locView.boundName p i m d).1 (locView.boundName p i m d).2).mp d,
      fun d => (iff' (globView.boundName a i m d).1 (globView.boundName a i m d).2).mpr d⟩
  obtain ⟨G',gf,vf⟩ := gh_larson_filter_pullback_of_slice Z fFn onto locView.condSubset
    condition ordered rows digits g vx
  exact sound G' x xf gf vf

#print axioms gh_larson_sound_of_atomic_slice
end UltimateL.Intro.RankMarker
