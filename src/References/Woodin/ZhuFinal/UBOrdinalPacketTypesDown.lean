import UBOrdinalPacketEncode
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem pair_typed_down (e : FullMap N M) {μ T : N.Domain}
    (ty : PairTyped (e.map μ) (e.map T)) : PairTyped μ T := by
  intro p pt
  obtain ⟨a,am,b,bm,ab⟩ := ty _ (e.mem.mpr pt)
  obtain ⟨a',b',ab',rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ab
  exact ⟨a',e.mem.mp am,b',e.mem.mp bm,ab'⟩

include Z W in
theorem finite_word_down (e : FullMap N M) {w s : N.Domain}
    (hw : N.IsOmega w) (f : ∃ n, M.mem n (e.map w) ∧ Fn0_d n (e.map w) (e.map s)) :
    ∃ n, N.mem n w ∧ Fn0_d n w s := by
  obtain ⟨Q,qs⟩ := ZF.fseq_space_exists_l J W hw w
  have hw' := image_omega_kp_l e.map e.inj e.full W K hw
  have img := image_fseq_l W Z e.map e.inj e.full hw hw' qs
  obtain ⟨n,nw,sf⟩ := f
  have si := (img (e.map s)).mpr ⟨n,nw,fn0_function_l K sf⟩
  obtain ⟨n,nw,sf⟩ := (qs s).mp (e.mem.mp si)
  exact ⟨n,nw,fn0_of_function_l (ZF.modelsKP W) sf⟩

include Z W in
theorem label_typed_down (e : FullMap N M) {w μ T : N.Domain}
    (hw : N.IsOmega w) (ty : LabelTyped (e.map w) (e.map μ) (e.map T)) :
    LabelTyped w μ T := by
  intro p pt
  obtain ⟨a,am,s,ab,sf⟩ := ty _ (e.mem.mpr pt)
  obtain ⟨a',s',ab',rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ab
  exact ⟨a',e.mem.mp am,s',ab',finite_word_down Z W e hw sf⟩

include Z W in
theorem response_typed_down (e : FullMap N M) {w T : N.Domain}
    (hw : N.IsOmega w) (ty : ResponseTyped (e.map w) (e.map T)) :
    ResponseTyped w T := by
  intro p pt
  obtain ⟨s,j,sj,sf,a,aw,b,bw,ab⟩ := ty _ (e.mem.mpr pt)
  obtain ⟨s',j',sj',rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full sj
  obtain ⟨a',b',ab',rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ab
  exact ⟨s',j',sj',finite_word_down Z W e hw sf,a',e.mem.mp aw,b',e.mem.mp bw,ab'⟩

include Z W in
theorem single_down (e : FullMap N M) {T : N.Domain} {p : M.Domain}
    (single : ∀ q, M.mem q (e.map T) ↔ q=p) :
    ∃ p₀, e.map p₀=p ∧ ∀ q, N.mem q T ↔ q=p₀ := by
  -- Keep the existing public parameter for compatibility.
  have _ := W
  have _ := Z
  obtain ⟨p₀,pt,ep⟩ := (e.full T p).mp ((single p).mpr rfl)
  exact ⟨p₀,ep,fun q=>⟨fun qt=>e.inj (((single _).mp (e.mem.mpr qt)).trans ep.symm),fun eq=>eq.symm ▸ pt⟩⟩

#print axioms label_typed_down
#print axioms response_typed_down
end UltimateL.HODSeat.UBScaleSource
