import UltimateL_WoodinGHBoundedNativeImage
import UltimateL_WoodinGHSeedDCWithoutChoice
/-! Read the actual supplied graph in a real-seed model, for the very same φ.
No singleton condition across different graphs, nor OD(x) in that seed, nor
a choice function in the ambient universe is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- All recovered objects are in the same chosen real-seed model.
The internal generator A need not be B, or have a presentation. -/
def GhNamedOriginalRoot (R θ S x : M.Domain) (φ : Formula 1 2) : Prop :=
  ∃ A U β T G, La_d S A ∧ La_d S U ∧ La_d S T ∧ La_d S G ∧
    M.MemberSubset A R ∧ Seed (M:=M) A R U ∧ M.mem β θ ∧
    Ja_d (M:=M) U β T ∧ M.TransitiveSet T ∧
    M.IsSetFunctionFromTo J G R T ∧ M.IsSetSurjectiveOnto J G R T ∧
    (∃ st : M.mem U T, GhReadyAt (M:=M) U T st) ∧ GhNativeRootDecoder (M:=M) T x φ

private theorem extractInner {N : Structure.{0}} (W : N.Models ZF)
    {w r f g x D : N.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP W)) w r)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP W)) w)
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) w f g)
    (xr : N.mem x r) (sub : N.MemberSubset D r) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d D r (ghTraceReal φ cl) (fun i => [x,f,g].get i)) :
    ∃ A U T G, N.MemberSubset A r ∧ Seed (M:=N) A r U ∧ N.TransitiveSet T ∧
      N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) G r T ∧
      N.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP W)) G r T ∧
      (∃ st : N.mem U T, GhReadyAt (M:=N) U T st) ∧ GhNativeRootDecoder (M:=N) T x φ := by
  obtain ⟨_,T,G,A,U,wf,_,_,_,ar,seed,ready,point⟩ :=
    (gh_trace_native_decoder_iff W real dc idx xr sub φ cl).mp yes
  exact ⟨A,U,T,G,ar,seed,wf.transitive,fn0_function_l (ZF.modelsKP W) wf.function,wf.onto,ready,point⟩

set_option maxHeartbeats 1500000 in
theorem gh_actual_named_original_root {w R θ B S E x f g : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R S)
    (xr : M.mem x R) (idx : Kc_index_d J w f g) (er : M.MemberSubset E R)
    (named : La_d S E) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) :
    GhNamedOriginalRoot Z R θ S x φ := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  let j := la_inner_l Z t.transitive
  let e : FullMap L M := ⟨Subtype.val,j.inj,j.full⟩
  let r := t.real Z
  let D : L.Domain := ⟨E,named⟩
  obtain ⟨y,yr,rfl⟩ := (e.full r x).mp xr
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W j (r:=r) real
  obtain rfl : w=v.val := real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K hv.1)
  obtain ⟨a,b,ii⟩ := kc_index_exists_l W hv.1
  obtain ⟨rfl,rfl⟩ := gh_index_unique Z idx (ii.image_l W Z e.map e.inj e.full hv.1)
  let args : Fin 3 → L.Domain := fun i => [y,a,b].get i
  have eqv : e.map ∘ args = (fun i => [e.map y,e.map a,e.map b].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have imm := rt_truth_of_full_real_set e (A:=D) (R:=r) (ghTraceReal φ cl) args
  rw [eqv] at imm
  obtain ⟨A,U,T,G,ar,seed,tr,fn,onto,⟨st,ready⟩,point⟩ :=
    extractInner W (D:=D) hv (gh_relative_dc_of_dc Z real dc br t v hv.1) ii yr (fun u hu => er u.val hu)
      φ cl (imm.mpr yes)
  have subA : M.MemberSubset A.val R := (image_subset_iff_l e.map e.inj e.full).mpr ar
  have seed' : Seed (M:=M) A.val R U.val := seed.image Z W j
  have tr' := image_transitive_l e.map e.full tr
  have fn' : M.IsSetFunctionFromTo J G.val R T.val :=
    image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full fn
  have onto' : M.IsSetSurjectiveOnto J G.val R T.val := by
    intro b bt
    obtain ⟨u,ut,rfl⟩ := (e.full T b).mp bt
    obtain ⟨c,cr,cu⟩ := onto u ut
    exact ⟨e.map c,e.mem.mpr cr,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 c u G).mp cu⟩
  have rd := gh_ready_at_full_image Z W e tr st ready
  obtain ⟨β,_,lv,_,_⟩ := gh_ready_limit Z tr' (e.mem.mpr st) rd
  have below := partial_level_below_theta Z th seed'.transitive lv
    (partialRealCode_of_surjection Z (fun _ => id) fn' onto')
  exact ⟨A.val,U.val,β,T.val,G.val,A.property,U.property,T.property,G.property,
    subA,seed',below,lv,tr',fn',onto',⟨e.mem.mpr st,rd⟩,
    (gh_exact_native_root_full_image e tr cl).mp point⟩

#print axioms gh_actual_named_original_root
end UltimateL.Intro.RankMarker
