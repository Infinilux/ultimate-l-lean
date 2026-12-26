import UltimateL_WoodinGHLarsonAtomicQuotient

/-! Restrict an actual ultrafilter to one of its members. Equality,
strict ordinal comparison and the local atomic rows pull back through
the actual function restrictions, with no class choice involved. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhVarFilterTrace (B U U' : M.Domain) : Prop :=
  ∀ A, M.mem A U' ↔ M.mem A U ∧ M.MemberSubset A B

include Z in
theorem gh_var_restrict_ultra {w D U B : M.Domain}
    (hw : M.IsOmega w) (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (cc : FilterZF.Cc_d w D U) (bu : M.mem B U) :
    ∃ U', GhVarFilterTrace (M:=M) B U U' ∧
      FilterZF.Maximal_d (ℳ:=M) B U' ∧ FilterZF.Cc_d w B U' := by
  let base := ultra.1.base_l
  have bd := base.bounds B bu
  obtainₛ U',trace := ⟪A ∈ U | A ⊆ B⟫
  have filt : FilterZF.IsFilter_d (ℳ:=M) B U' := by
    refine ⟨fun A au => ((trace A).mp au).2,(trace B).mpr ⟨bu,fun _ h => h⟩,?_,?_⟩
    · intro A C au ac cb
      exact (trace C).mpr ⟨ultra.1.2.2.1 A C ((trace A).mp au).1 ac
        (fun d dc => bd d (cb d dc)),cb⟩
    · intro A C au cu
      obtain ⟨T,tu,ta,tc⟩ := base.meet A C ((trace A).mp au).1 ((trace C).mp cu).1
      exact ⟨T,(trace T).mpr ⟨tu,fun d dt => ((trace A).mp au).2 d (ta d dt)⟩,ta,tc⟩
  have proper : FilterZF.Proper_d (ℳ:=M) U' :=
    fun A au => ultra.2.1 A ((trace A).mp au).1
  refine ⟨U',trace,FilterZF.maximal_of_decides_d K filt proper ?_,?_⟩
  · intro A C ab diff
    obtainₛ P,pow := ⟪𝒫(D)⟫
    obtainₛ T,comp := ⟪d ∈ D | d ∉ A⟫
    rcases FilterZF.maximal_decides_d K pow ultra (fun d da => bd d (ab d da)) comp with au|tu
    · exact .inl ((trace A).mpr ⟨au,ab⟩)
    obtain ⟨S,su,sb,st⟩ := base.meet B T bu tu
    have cb : M.MemberSubset C B := fun d dc => ((diff d).mp dc).1
    have cu := ultra.1.2.2.1 S C su
      (fun d ds => (diff d).mpr ⟨sb d ds,((comp d).mp (st d ds)).2⟩)
      (fun d dc => bd d (cb d dc))
    exact .inr ((trace C).mpr ⟨cu,cb⟩)
  · intro F ff
    have ff' := ff.mono_target_l (fun A au => ((trace A).mp au).1)
    obtain ⟨d,_,meet⟩ := cc F ff'
    obtain ⟨i,_,iw⟩ := hw.1.1
    obtain ⟨A,au,ia⟩ := ff.2.1 i iw
    exact ⟨d,((trace A).mp au).2 d (meet i A iw ia),meet⟩

theorem gh_var_large_restrict_iff {D U B U' : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U) (bu : M.mem B U)
    (trace : GhVarFilterTrace (M:=M) B U U') {P P' : M.Domain → Prop}
    (onB : ∀ d, M.mem d B → (P d ↔ P' d)) :
    (∃ A, M.mem A U ∧ ∀ d, M.mem d A → P d) ↔
      (∃ A, M.mem A U' ∧ ∀ d, M.mem d A → P' d) := by
  constructor
  · rintro ⟨A,au,ar⟩
    obtain ⟨C,cu,ca,cb⟩ := base.meet A B au bu
    exact ⟨C,(trace C).mpr ⟨cu,cb⟩,fun d dc => (onB d (cb d dc)).mp (ar d (ca d dc))⟩
  · rintro ⟨A,au,ar⟩
    obtain ⟨au',ab⟩ := (trace A).mp au
    exact ⟨A,au',fun d da => (onB d (ab d da)).mpr (ar d da)⟩

theorem gh_var_supported_restrict {D U B U' V V' f g : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U) (bu : M.mem B U)
    (trace : GhVarFilterTrace (M:=M) B U U')
    (vr : M.IsRestrictionOf J V' V B) (fr : M.IsRestrictionOf J g f B) :
    GhVarAddressLarge (M:=M) U V f ↔ GhVarAddressLarge (M:=M) U' V' g := by
  apply gh_var_large_restrict_iff base bu trace
  intro d db
  constructor
  · rintro ⟨Y,x,dY,dx,xy⟩
    exact ⟨Y,x,(vr.2 d Y).mpr ⟨db,dY⟩,(fr.2 d x).mpr ⟨db,dx⟩,xy⟩
  · rintro ⟨Y,x,dY,dx,xy⟩
    exact ⟨Y,x,((vr.2 d Y).mp dY).2,((fr.2 d x).mp dx).2,xy⟩

theorem gh_var_comparisons_restrict {D U B U' κ f g f' g' : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U) (bu : M.mem B U)
    (trace : GhVarFilterTrace (M:=M) B U U')
    (fr : M.IsRestrictionOf J f' f B) (gr : M.IsRestrictionOf J g' g B) :
    (Rp_eq_d κ U f g ↔ Rp_eq_d κ U' f' g') ∧
      (GhRankModLt (M:=M) D U f g ↔ GhRankModLt (M:=M) B U' f' g') := by
  constructor
  · apply gh_var_large_restrict_iff base bu trace
    intro d db
    constructor
    · rintro ⟨x,xκ,xf,xg⟩
      exact ⟨x,xκ,(fr.2 d x).mpr ⟨db,xf⟩,(gr.2 d x).mpr ⟨db,xg⟩⟩
    · rintro ⟨x,xκ,xf,xg⟩
      exact ⟨x,xκ,((fr.2 d x).mp xf).2,((gr.2 d x).mp xg).2⟩
  · apply gh_var_large_restrict_iff base bu trace
    intro d db
    constructor
    · rintro ⟨_,x,y,xf,yg,xy⟩
      exact ⟨db,x,y,(fr.2 d x).mpr ⟨db,xf⟩,(gr.2 d y).mpr ⟨db,yg⟩,xy⟩
    · rintro ⟨_,x,y,xf,yg,xy⟩
      exact ⟨base.bounds B bu d db,x,y,((fr.2 d x).mp xf).2,((gr.2 d y).mp yg).2,xy⟩

theorem gh_var_atom_large_restrict {D U B U' L k f g f' g' : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U) (bu : M.mem B U)
    (trace : GhVarFilterTrace (M:=M) B U U')
    (fr : M.IsRestrictionOf J f' f B) (gr : M.IsRestrictionOf J g' g B) :
    GhVarAtomLarge (M:=M) U L k f g ↔ GhVarAtomLarge (M:=M) U' L k f' g' := by
  apply gh_var_large_restrict_iff base bu trace
  intro d db
  constructor
  · rintro ⟨x,y,xf,yg,loc⟩
    exact ⟨x,y,(fr.2 d x).mpr ⟨db,xf⟩,(gr.2 d y).mpr ⟨db,yg⟩,loc⟩
  · rintro ⟨x,y,xf,yg,loc⟩
    exact ⟨x,y,((fr.2 d x).mp xf).2,((gr.2 d y).mp yg).2,loc⟩

#print axioms gh_var_restrict_ultra
#print axioms gh_var_large_restrict_iff
#print axioms gh_var_supported_restrict
#print axioms gh_var_comparisons_restrict
#print axioms gh_var_atom_large_restrict
end UltimateL.Intro.RankMarker
