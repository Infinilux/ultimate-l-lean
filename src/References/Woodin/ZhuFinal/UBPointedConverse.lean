import UBPointedBitDecode
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 3000000

/-- The reverse implication of the true pointed-tree density theorem:
from any prescribed real, code its graph into a branch of the actual
perfect tree; all the split data come from L(S,T), and the pointed
condition puts them inside L(S,y), where the input is decoded. -/
theorem vp_pointed_tree_positive {w R S F B T : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (space : Fseq_space_d J w w F)
    (pointed : VpPointedPerfect (M:=M) R S F B T) :
    RelPositive R S B := by
  intro x xr
  obtain ⟨A,seed⟩ := seed_exists Z S T
  let N := relativeModel Z A
  let W := la_model_zf_l A Z seed.transitive
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let T0 : N.Domain := ⟨T,seed.contains_right Z⟩
  obtain ⟨w0,w0w⟩ := ZF.exists_omega W
  have ew : e.map w0=w := (real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K w0w)).symm
  obtain ⟨F0,space0⟩ := ZF.fseq_space_exists_l I W w0w w0
  have eF : e.map F0=F := Z.1.eq_of_same_members _ _ fun s=>
    (finite_natural_space_image Z W e w0w space0 s).trans (ew.symm ▸ space s).symm
  have real' : Baire_d J (e.map w0) R := ew.symm ▸ real
  have perf' : VpPerfectTree (M:=M) R (e.map F0) (e.map T0) := eF.symm ▸ pointed.1
  obtain ⟨P0,np0⟩ := npair_exists_l I W w0w
  have sub : N.MemberSubset T0 F0 := fun b bt=>e.mem.mp (eF.symm ▸ pointed.1.1.1 (e.map b) (e.mem.mpr bt))
  have ne : ∃ b,N.mem b T0 := by
    obtain ⟨b,bt⟩ := pointed.1.2.1
    obtain ⟨b0,b0t,eb⟩ := (e.full T0 b).mp bt
    exact ⟨b0,b0t⟩
  have ls := vp_finite_split_down Z W e (R:=w0) w0w real' space0 perf'
  obtain ⟨U0,dup,U0ne,sp0⟩ := vp_duplicate_tree W space0 np0 sub ne ls
  obtain ⟨Id,idb⟩ := ZF.exists_identityBijection W I w0
  have count := ZF.countable_fseq_l I W w0w ⟨Id,idb.1⟩ space0
  obtain ⟨L0,H0,split0⟩ := splitting_l I W w0w count (fun b bu=>((dup b).mp bu).1) sp0
  obtain ⟨a0,a0u⟩ := U0ne
  have bigdup b (bu : M.mem b (e.map U0)) :
      ∃ s,M.mem s T ∧ Fp_d J (e.map w0) (e.map P0) b s s := by
    obtain ⟨b0,b0u,eb⟩ := (e.full U0 b).mp bu
    subst b
    obtain ⟨_,s,st,fp⟩ := (dup b0).mp b0u
    exact ⟨e.map s,e.mem.mpr st,vp_fp_image Z W e np0 fp⟩
  obtain ⟨y,C,yr,branch,cf,start,step,pre⟩ := vp_bit_branch Z real' (ew.symm ▸ dc)
    (finite_natural_space_image Z W e w0w space0) (vp_npair_image Z W e np0)
    (eF.symm ▸ pointed.1.1) (vp_split_image Z W e np0 split0) bigdup
    (e.mem.mpr a0u) (x:=x)
  obtain ⟨yb,Ty⟩ := pointed.2 y yr (eF ▸ branch)
  obtain ⟨B0,sy⟩ := seed_exists Z S y
  let N' := relativeModel Z B0
  let W' := la_model_zf_l B0 Z sy.transitive
  let e' : FullMap N' M := ⟨Subtype.val,(la_inner_l Z sy.transitive).inj,(la_inner_l Z sy.transitive).full⟩
  let y0 : N'.Domain := ⟨y,sy.contains_right Z⟩
  obtain ⟨j,comm⟩ := relative_mono_map Z seed (sy.contains_left Z) ((rel_le_seed Z sy).mp Ty) sy.transitive
  have comm' q : e'.map (j.map q)=e.map q := comm q
  have hw' := image_omega_kp_l j.map j.inj j.full W (ZF.modelsKP W') w0w
  have np' := vp_npair_image W' W j np0
  have sp' := vp_split_image W' W j np0 split0
  have fs' := finite_natural_space_image W' W j w0w space0
  have x' : M.IsSetFunctionFromTo J x (e'.map (j.map w0)) (e'.map (j.map w0)) := by
    rw [comm',ew]
    exact (real.2 x).mp xr
  have y' : M.IsSetFunction J (e'.map y0) := ((real.2 y).mp yr).1
  have cf' : M.IsSetFunctionFromTo J C (e'.map (j.map w0)) (e'.map (j.map U0)) := by
    rw [comm',comm']
    exact cf
  have start' : ∀ o,(∀ q,¬ M.mem q o) → Rd_entry_d o (e'.map (j.map a0)) C := by
    rw [comm']
    exact start
  have step' : ∀ n m b c,M.SuccessorOf m n → Rd_entry_d n b C → Rd_entry_d m c C →
        VpBitStep Z (e'.map (j.map P0)) x (e'.map (j.map L0)) (e'.map (j.map H0)) n b c := by
    rw [comm',comm',comm']
    exact step
  have pre' : ∀ n b,Rd_entry_d n b C → Pre_d J (e'.map (j.map w0)) (e'.map (j.map P0)) b (e'.map y0) := by
    rw [comm',comm']
    exact pre
  obtain ⟨x0,ex⟩ := vp_bit_decode_local Z W' e' hw' np' fs' sp' (j.mem.mpr a0u) x' y' cf' start' step' pre'
  exact ⟨y,yr,yb,(rel_le_seed Z sy).mpr (ex ▸ x0.property)⟩

/-- Both sides of the pointed-tree density theorem have now been
proved for actual internal reals, with native AD and DC. -/
theorem vp_pointed_positive_iff {w R S F B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sord : ∀ q,M.mem q S → M.IsOrdinal q) (space : Fseq_space_d J w w F) :
    RelPositive R S B ↔ ∃ T,VpPointedPerfect (M:=M) R S F B T :=
  ⟨vp_actual_pointed_perfect_tree Z real ad sord space,fun ⟨_T,pointed⟩=>vp_pointed_tree_positive Z real dc space pointed⟩

#print axioms vp_pointed_positive_iff
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
