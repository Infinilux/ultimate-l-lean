import UltimateL_WoodinGHRichHull

/-! Eliminate the HC test's auxiliary ordinal. For each challenge
a record both positive and negative membership in the original ordinal.
The same ordinal is used throughout if it is hereditarily countable. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w q c x a r : M.Domain} (hw : M.IsOmega w)

include Z hw in
theorem gh_rich_param (oq : M.IsOrdinal q) :
    ∃ (fixed : Bool) (c : M.Domain), M.IsOrdinal c ∧ M.CardinalLessOrEqual J c w ∧
      Kh_counted_d w c ∧ GhRichParam (M:=M) fixed w q c := by
  by_cases qh : Kh_counted_d w q
  · obtain ⟨A,tr,⟨f,inj⟩,qa,_⟩ := gh_hull_support Z hw qh qh
    obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J (tr q qa)
    exact ⟨true,q,oq,ZF.exists_compositionInjection Z J inc inj,qh,rfl⟩
  obtain ⟨ι,inj,_⟩ := ZF.exists_identityBijection Z J w
  refine ⟨false,w,hw.isOrdinal K,⟨ι,inj⟩,(gh_counted_omega_reals Z hw).1,?_⟩
  intro z zh oz
  rcases KP.ordinal_trichotomy_l K oz oq with eq|zq|qz
  · exact (qh (eq ▸ zh)).elim
  · exact zq
  exact (qh (gh_hc_trans z zh _ qz)).elim

def GhRichProfile (φ : Formula 1 2) (w q y : M.Domain) : Prop :=
  ∀ a, Kh_counted_d w a → ∃ B r, Kh_counted_d w B ∧ M.TransitiveSet B ∧
    M.mem a B ∧ M.mem w B ∧ M.IsOrdinal r ∧ M.MemberSubset r q ∧
    (Kh_counted_d w q → r = q) ∧ (∀ z, M.mem z a → (M.mem z r ↔ M.mem z q)) ∧
    GhMovePoint (M:=M) φ B r y

include Z in
theorem gh_rich_trace (fixed : Bool) (oq : M.IsOrdinal q) (param : GhRichParam (M:=M) fixed w q c)
    (ord : M.IsOrdinal r) (rh : Kh_counted_d w r) (mark : GhRichMark (M:=M) fixed c a r) :
    M.MemberSubset r q ∧ (Kh_counted_d w q → r = q) ∧
      ∀ z, M.mem z a → (M.mem z r ↔ M.mem z q) := by
  cases fixed
  · change ∀ z, Kh_counted_d w z → M.IsOrdinal z → M.mem z q at param
    change ∀ z, M.mem z a → M.IsOrdinal z → M.mem z r at mark
    have sub := oq.transitive.memberSubset (param r rh ord)
    exact ⟨sub,fun qh => (KP.mem_irrefl_d K q (param q qh oq)).elim,
      fun z za => ⟨sub z,fun zq => mark z za (oq.mem zq)⟩⟩
  change q = c at param
  change r = c at mark
  have eq := mark.trans param.symm
  rw [eq]
  exact ⟨fun _ => id,fun _ => rfl,fun _ _ => Iff.rfl⟩

include Z in
theorem gh_rich_profile (φ : Formula 1 2) (fixed : Bool) (oq : M.IsOrdinal q)
    (param : GhRichParam (M:=M) fixed w q c) (hit : GhRich (M:=M) φ fixed w x c) :
    GhRichProfile (M:=M) φ w q x := by
  intro a ah
  obtain ⟨B,bh,tb,ab,wb,r,ord,mark,ok⟩ := hit a ah
  obtain ⟨le,eq,read⟩ := gh_rich_trace Z fixed oq param ord (gh_hc_trans B bh r ok.choose) mark
  exact ⟨B,r,bh,tb,ab,wb,ord,le,eq,read,ok⟩

#print axioms gh_rich_param
#print axioms gh_rich_trace
#print axioms gh_rich_profile
end UltimateL.Intro.RankMarker
