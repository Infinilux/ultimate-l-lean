import UltimateL_WoodinGHRealCollection
import UltimateL_WoodinRemark44JensenCover
import UltimateL_WoodinGHLowDefinition

/-! Complete a real-surjected transitive certificate chart with the
actual witness sets for every projected real. The extension contains
all witnesses of the selected collection but preserves all old chart
objects literally. No uniformization of a relation on P(R) or
pointwise choice of a set of reals is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private def steelSoundSlots : Fin 4 → Term 7 :=
  fun i => [.bound 1,.bound 4,.bound 5,.bound 6].get i

private noncomputable def steelSoundBody (φ : Rt_form_m 4) : Formula 1 7 :=
  .conj (Formula.subset .newest (.bound 2))
    (.disj (.neg (.mem (.bound 1) (.bound 3)))
      (rt_lower_m φ .newest (.bound 2) steelSoundSlots))

private theorem steelSoundClosed (φ : Rt_form_m 4) : (steelSoundBody φ).FreeClosed :=
  ⟨(Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩,
    ⟨rfl,rfl⟩,rt_lower_closed_l φ .newest (.bound 2) steelSoundSlots rfl rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))⟩

private noncomputable def steelSoundSchema (φ : Rt_form_m 4) : BinarySchema 5 :=
  ⟨closedₛ[steelSoundClosed φ] steelSoundBody φ⟩

include Z in
private theorem steel_sound_schema_read {R E x f g : M.Domain} (φ : Rt_form_m 4) (y B : M.Domain) :
    (steelSoundSchema φ).denote (⟨fun i => [R,E,x,f,g].get i,fun _ => R⟩ : Env M 5) y B ↔
      M.MemberSubset B R ∧ (¬ M.mem y E ∨ Rt_truth_d B R φ (fun i => [y,x,f,g].get i)) := by
  let ρ : Env M 5 := ⟨fun i => [R,E,x,f,g].get i,fun _ => R⟩
  simp only [steelSoundSchema,schema_eval,steelSoundBody,Formula.satisfies_conj_iff,
    Formula.satisfies_subset_iff,Formula.satisfies_disj_iff,Formula.satisfies_neg_iff,
    Formula.satisfies_mem_iff,rt_lower_sat_l Z.1]
  have eq : (fun i => (steelSoundSlots i).eval ((ρ.push y).push B)) = fun i => [y,x,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  exact and_congr Iff.rfl (or_congr Iff.rfl (Iff.of_eq (congrArg (Rt_truth_d B R φ) eq)))

include Z in
set_option maxHeartbeats 2200000 in
/-- Given a real-surjected transitive chart and a sound projection E,
extend the chart to carry a successful real-set witness for every
member of E. The original tree, its stage and tags, and its actual
kernel certificates can all be kept unchanged in the old chart. -/
theorem gh_steel_sound_chart_extend {w R A S E C N x f g : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (gen : ∀ y, La_d S y) (xr : M.mem x R)
    (tr : M.TransitiveSet C) (inc : M.MemberSubset R C)
    (nf : M.IsSetFunctionFromTo J N R C) (no : M.IsSetSurjectiveOnto J N R C)
    (φ : Rt_form_m 4)
    (sound : ∀ y, M.mem y R → M.mem y E →
      ∃ B, M.MemberSubset B R ∧ Rt_truth_d B R φ (fun i=>[y,x,f,g].get i)) :
    ∃ C' N', M.TransitiveSet C' ∧ M.MemberSubset C C' ∧
      M.IsSetFunctionFromTo J N' R C' ∧ M.IsSetSurjectiveOnto J N' R C' ∧
      ∀ y, M.mem y R → M.mem y E →
      ∃ B, M.mem B C' ∧ M.MemberSubset B R ∧ Rt_truth_d B R φ (fun i=>[y,x,f,g].get i) := by
  let ρ : Env M 5 := ⟨fun i=>[R,E,x,f,g].get i,fun _=>R⟩
  have total y (yr : M.mem y R) : ∃ B, (steelSoundSchema φ).denote ρ y B := by
    by_cases h : M.mem y E
    · obtain ⟨B,bs,bh⟩ := sound y yr h
      exact ⟨B,(steel_sound_schema_read Z φ y B).mpr ⟨bs,.inr bh⟩⟩
    · obtain ⟨e,empty⟩ := KP.exists_empty K
      exact ⟨e,(steel_sound_schema_read Z φ y e).mpr ⟨fun a ae => (empty a ae).elim,.inl h⟩⟩
  obtain ⟨G,fn,safe,cover⟩ := gh_real_collection Z real sub seed gen (steelSoundSchema φ) ρ total
  obtainₛ P,pow := ⟪𝒫(R)⟫
  obtainₛ U,read := ⟪B ∈ P | ∃ r ∈ R, rd_entry0_sat_l(r,B,G)⟫
  have range {r B : M.Domain} (rr : M.mem r R) (rb : Rd_entry_d r B G) : M.mem B U := by
    obtain ⟨y,_,pass⟩ := safe r B rb
    exact (read B).mpr ⟨(pow B).mpr ((steel_sound_schema_read Z φ y B).mp pass).1,r,rr,rb⟩
  obtainₛ Sing,sg := ⟪{x}⟫
  obtainₛ V,un := ⟪U ∪ Sing⟫
  obtainₛ (point) H,hf,hr := ⟪r ∈ R ↦ B ∈ V | rd_entry0_sat_l(r,B,G) ∨
    (GhEqual(B,x) ∧ ¬ ∃ B' ∈ U, rd_entry0_sat_l(r,B',G))⟫ using J
  case value =>
    intro r rr
    by_cases hit : ∃ B, Rd_entry_d r B G
    · obtain ⟨B,rb⟩ := hit
      have bu := range rr rb
      refine ⟨B,(un B).mpr (.inl bu),.inl rb,?_⟩
      rintro B' (rb'|⟨_,no⟩)
      · exact fn _ _ _ rb rb'
      · exact (no ⟨B,bu,rb⟩).elim
    · refine ⟨x,(un x).mpr (.inr ((sg x).mpr rfl)),.inr ⟨rfl,fun ⟨B,_,rb⟩=>hit ⟨B,rb⟩⟩,?_⟩
      rintro B (rb|⟨same,_⟩)
      · exact (hit ⟨B,rb⟩).elim
      · exact same.symm
  obtain ⟨Y,yrange⟩ := ZF.exists_range_of_setFunction Z J hf.1 hf.2.1
  have yf : M.IsSetFunctionFromTo J H R Y :=
    ⟨hf.1,hf.2.1,fun r rr => (hf.2.2 r rr).imp fun B h => ⟨(yrange B).mpr ⟨r,h.2⟩,h.2⟩⟩
  have yo : M.IsSetSurjectiveOnto J H R Y := fun B by' => by
    obtain ⟨r,rb⟩ := (yrange B).mp by'
    exact ⟨r,hf.input_mem_of_pairMember rb,rb⟩
  obtainₛ C',union := ⟪C ∪ Y⟫
  obtain ⟨N',nf',no'⟩ := baire_union_surj Z real union nf no yf yo
  have tc : M.TransitiveSet C' := by
    intro v vc y yv
    rcases (union v).mp vc with vc|vy
    · exact (union y).mpr (.inl (tr v vc y yv))
    · obtain ⟨r,_,rv⟩ := yo v vy
      rcases (un v).mp (hf.output_mem_of_pairMember rv) with vu|vs
      · exact (union y).mpr (.inl (inc y ((pow v).mp ((read v).mp vu).1 y yv)))
      · exact (union y).mpr (.inl (tr x (inc x xr) y ((sg v).mp vs ▸ yv)))
  refine ⟨C',N',tc,fun v vc => (union v).mpr (.inl vc),nf',no',?_⟩
  intro y yr ye
  obtain ⟨r,rr,B,rb,pass⟩ := cover y yr
  obtain ⟨bs,pr⟩ := (steel_sound_schema_read Z φ y B).mp pass
  have bv := (un B).mpr (.inl (range rr rb))
  have rB := (hr r B).mpr ⟨rr,.inl rb⟩
  exact ⟨B,(union B).mpr (.inr ((yrange B).mpr ⟨r,rB⟩)),bs,
    pr.elim (fun h=>(h ye).elim) id⟩

#print axioms gh_steel_sound_chart_extend
end UltimateL.Intro.RankMarker
