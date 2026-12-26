import UltimateL_WoodinGHSteelFiniteAttempt

/-! Steel DMT §7.2, simultaneous real and attempted measure/ordinal tracks.
The finite node test does not use the completed real as a parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 4000000 in
set_predicate Gh72UniformTree / gh72UniformTree_m (w N X q T κ Q B p DP C H S) in M using Z, Z.1 :=
  ⟪∀ a, a ∈ S ↔ a ∈ H ∧
    ∀ k ∈ w, ∀ v s b, Fn0_d(k,C,v) → v ⊆ a →
      Fn0_d(k,w,s) → Fn0_d(k,DP,b) → Td_zip_d(s,b,v) →
        Gh72Trial(w,N,X,q,T,κ,Q,B,p,s,k,b)⟫

variable {w N X q T κ Q B p DP C H S : M.Domain}

include Z in
set_option maxHeartbeats 4000000 in
theorem gh_steel_uniform_attempt_tree (w N X q T κ Q B p DP C H : M.Domain) :
    ∃ S, Tree_d H S ∧ Gh72UniformTree (M:=M) w N X q T κ Q B p DP C H S := by
  obtainₛ S,law := ⟪a ∈ H | ∀ k ∈ w, ∀ v s b, Fn0_d(k,C,v) → v ⊆ a →
    Fn0_d(k,w,s) → Fn0_d(k,DP,b) → Td_zip_d(s,b,v) →
      Gh72Trial(w,N,X,q,T,κ,Q,B,p,s,k,b)⟫
  exact ⟨S,⟨fun a h => ((law a).mp h).1,fun a ha d dh da =>
    (law d).mpr ⟨dh,fun k kw v s b vf vd sf bf zip =>
      ((law a).mp ha).2 k kw v s b vf (fun i hi => da i (vd i hi)) sf bf zip⟩⟩,law⟩

include Z in
private theorem gh72_label_prefix {x s u k A : M.Domain} (hw : M.IsOmega w)
    (kw : M.mem k w) (xf : Fn0_d w w x) (sf : Fn0_d k w s) (sx : M.MemberSubset s x)
    (uf : Fn0_d k p u) :
    GhLabelRun (M:=M) w q κ Q B A s u ↔ GhLabelRun (M:=M) w q κ Q B A x u := by
  refine ⟨?_,?_⟩
  · intro h n m a b U V c d suc af ax bf bx au bv na md active
    have mk := (uf.bound_l md).1
    have nk := ((hw.isOrdinal K).mem kw).transitive m mk n suc.predecessor_mem
    exact h n m a b U V c d suc af
      (gh_word_cut Z af sf (fn0_function_l K xf).1 ax sx
        (((hw.isOrdinal K).mem kw).transitive.memberSubset nk)) bf
      (gh_word_cut Z bf sf (fn0_function_l K xf).1 bx sx
        (((hw.isOrdinal K).mem kw).transitive.memberSubset mk)) au bv na md active
  · intro h n m a b U V c d suc af as' bf bs' au bv na md active
    exact h n m a b U V c d suc af (fun i hi => sx i (as' i hi)) bf
      (fun i hi => sx i (bs' i hi)) au bv na md active

include Z in
private theorem gh72_trial_prefix {x s k b : M.Domain} (hw : M.IsOmega w)
    (kw : M.mem k w) (xf : Fn0_d w w x) (sf : Fn0_d k w s) (sx : M.MemberSubset s x) :
    Gh72Trial (M:=M) w N X q T κ Q B p s k b ↔ Gh72Trial (M:=M) w N X q T κ Q B p x k b := by
  refine exists_congr fun G => and_congr_right fun _ => exists_congr fun A => exists_congr fun u =>
    and_congr_right fun _ => and_congr_right fun uf => and_congr_right fun _ =>
      gh72_label_prefix Z (κ:=κ) (Q:=Q) (B:=B) (q:=q) (A:=A) hw kw xf sf sx uf

include Z in
set_option maxHeartbeats 4000000 in
theorem gh_steel_uniform_attempt_branch {J₁ S₁ x b a : M.Domain} (hw : M.IsOmega w)
    (pair : M.IsCartesianProduct J C w DP) (words : Fseq_space_d J w C H)
    (fs : Fseq_space_d J w DP J₁)
    (uniform : Gh72UniformTree (M:=M) w N X q T κ Q B p DP C H S)
    (fixed : Gh72Tree (M:=M) w N X q T κ Q B p x DP J₁ S₁)
    (xf : Fn0_d w w x) (_bf : Fn0_d w DP b) (_af : Fn0_d w C a)
    (zip : Td_zip_d x b a) : Branch_d H S a ↔ Branch_d J₁ S₁ b := by
  refine ⟨?_,?_⟩
  · intro h c ch cb
    refine (fixed c).mpr ⟨ch,?_⟩
    intro k kw v vf vc
    obtain ⟨s,sf,sx,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) kw
    have sub := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sx
    have sf' := fn0_of_function_l K sf
    obtain ⟨d,df,zip'⟩ := td_zip_exists_l Z pair sf' vf
    have da := (Td_zip_d.subset_l Z sf' vf df zip' zip).mpr ⟨sub,fun i hi => cb i (vc i hi)⟩
    have dh := (words d).mpr ⟨k,kw,fn0_function_l K df⟩
    have ht := ((uniform d).mp (h d dh da)).2 k kw d s v df (fun _ h => h) sf' vf zip'
    exact (gh72_trial_prefix Z hw kw xf sf' sub).mp ht
  · intro h d dh da
    refine (uniform d).mpr ⟨dh,?_⟩
    intro k kw v s c vf vd sf cf zip'
    obtain ⟨sx,cb⟩ := (Td_zip_d.subset_l Z sf cf vf zip' zip).mp (fun i hi => da i (vd i hi))
    have ch := (fs c).mpr ⟨k,kw,fn0_function_l K cf⟩
    have ht := ((fixed c).mp (h c ch cb)).2 k kw c cf fun _ h => h
    exact (gh72_trial_prefix Z hw kw xf sf sx).mpr ht

include Z in
set_option maxHeartbeats 4000000 in
theorem gh_steel_uniform_attempt_projection {I D P θ E J₁ : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (enum : GhEnumeration (M:=M) w N)
    (dp : M.IsCartesianProduct J DP D p) (pair : M.IsCartesianProduct J C w DP)
    (fs : Fseq_space_d J w DP J₁) (words : Fseq_space_d J w C H)
    (fam : GhFamily (M:=M) w P I D X) (tr : GhContinuousMap Z w θ I X q T E)
    (tree : Gh72UniformTree (M:=M) w N X q T κ Q B p DP C H S) {x}
    (xf : Fn0_d w w x) :
    Tp_projection_d J w w C H S x ↔ ∃ F t, GhCandidate (M:=M) w X q T κ Q B p x F t := by
  obtain ⟨F₀,_,fixed⟩ := gh_steel_finite_attempt_tree Z w N X q T κ Q B p x DP J₁
  constructor
  · intro proj
    obtain ⟨b,a,bf,af,zip,br⟩ := (tp_zip_branch_l Z pair xf).mp proj
    obtain ⟨F,t,yes,_,_⟩ := gh_steel_finite_attempt_decode Z hw idx enum dp fs fam tr fixed xf bf
      ((gh_steel_uniform_attempt_branch Z hw pair words fs tree fixed xf bf af zip).mp br)
    exact ⟨F,t,yes⟩
  · rintro ⟨F,t,yes⟩
    obtain ⟨b,bf,br⟩ := gh_steel_finite_attempt_encode Z hw idx enum dp fam fixed yes
    obtain ⟨a,af,zip⟩ := td_zip_exists_l Z pair xf bf
    exact (tp_zip_branch_l Z pair xf).mpr ⟨b,a,bf,af,zip,
      (gh_steel_uniform_attempt_branch Z hw pair words fs tree fixed xf bf af zip).mpr br⟩

include Z in
set_option maxHeartbeats 8000000 in
theorem gh_steel_uniform_attempt_tree_od (hw : M.IsOmega w)
    (od : ∀ i : Fin 12, Od_d ([w,N,X,q,T,κ,Q,B,p,DP,C,H].get i))
    (tree : Gh72UniformTree (M:=M) w N X q T κ Q B p DP C H S) : Od_d S := by
  let φ : UnarySchema 12 := ⟨closedₛ gh72UniformTree_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)
    (.bound 11) (.bound 12) .newest⟩
  let ρ : Env M 12 := ⟨fun i => [w,N,X,q,T,κ,Q,B,p,DP,C,H].get i,fun _ => w⟩
  apply gh_od_from_parameters Z hw φ ρ od
  intro A
  have sat : φ.denote ρ A ↔ Gh72UniformTree (M:=M) w N X q T κ Q B p DP C H A := by
    simp only [φ,schema_eval,gh72UniformTree_sat_l Z]
    rfl
  exact sat.trans ⟨fun h => Z.1.eq_of_same_members A S (fun b => (h b).trans (tree b).symm),
    fun h => h.symm ▸ tree⟩

#print axioms gh_steel_uniform_attempt_tree
#print axioms gh_steel_uniform_attempt_branch
#print axioms gh_steel_uniform_attempt_projection
#print axioms gh_steel_uniform_attempt_tree_od
end UltimateL.Intro.RankMarker
