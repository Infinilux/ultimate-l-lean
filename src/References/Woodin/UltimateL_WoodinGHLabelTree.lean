import UltimateL_WoodinGHThreadObstruction
import UltimateL_WoodinGHNegativeLiftSystems
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection

/-! # A complement tree for the positive homogeneous system

Test a drop only where the current section is large. On a positive
branch this guard always holds. Away from the projection the definition
does not require that the rows project or even concentrate on the tree.
The universal test on subwords makes the tree closed under restriction. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P κ Q T F p D G S x t b : M.Domain}

set_predicate GhActive / ghActive_m (m P Q T u V) in M :=
  ⟪∃ E ∈ V, ∀ v ∈ E, Fn0_d(m,P,v) ∧ ∃ q ∈ T, Fn0_d(m,Q,q) ∧ Td_zip_d(u,v,q)⟫

set_predicate GhLabelRun / ghLabelRun_m (ω P κ Q T F x t) in M using Z, Z.1 :=
  ⟪∀ n m s u U V a b, Formula.satisfies_isSuccessor_iff(m,n) →
    Fn0_d(n,ω,s) → s ⊆ x → Fn0_d(m,ω,u) → u ⊆ x →
    rd_entry0_sat_l(s,U,F) → rd_entry0_sat_l(u,V,F) →
    rd_entry0_sat_l(n,a,t) → rd_entry0_sat_l(m,b,t) →
    GhActive(m,P,Q,T,u,V) → GhLabelDrop(n,m,P,κ,U,V,a,b)⟫

set_predicate GhLabelNode / ghLabelNode_m (ω P κ Q T F p D b) in M using Z, Z.1 :=
  ⟪∀ r, r ⊆ b → ∀ i s t, Fn0_d(i,ω,s) → Fn0_d(i,p,t) → Fn0_d(i,D,r) →
    Td_zip_d(s,t,r) → GhLabelRun(ω,P,κ,Q,T,F,s,t)⟫

set_predicate GhLabelTree / ghLabelTree_m (ω P κ Q T F p D G S) in M using Z, Z.1 :=
  ⟪∀ b, b ∈ S ↔ b ∈ G ∧ GhLabelNode(ω,P,κ,Q,T,F,p,D,b)⟫

include Z in
theorem gh_label_tree (ω P κ Q T F p D G : M.Domain) :
    ∃ S, Tree_d G S ∧ GhLabelTree (M := M) ω P κ Q T F p D G S := by
  obtainₛ S, read := ⟪b ∈ G | GhLabelNode(ω,P,κ,Q,T,F,p,D,b)⟫
  refine ⟨S,⟨fun q h => ((read q).mp h).1,?_⟩,read⟩
  intro q h r rg rq
  exact (read r).mpr ⟨rg,fun u ur => ((read q).mp h).2 u (fun i hi => rq i (ur i hi))⟩

include Z in
theorem gh_label_tree_od
    (ow : Od_d ω) (oP : Od_d P) (ok : Od_d κ) (oQ : Od_d Q) (oT : Od_d T) (oF : Od_d F)
    (op : Od_d p) (oD : Od_d D) (oG : Od_d G) (hw : M.IsOmega ω)
    (tree : GhLabelTree (M := M) ω P κ Q T F p D G S) : Od_d S := by
  let ψ : UnarySchema 9 := ⟨closedₛ ghLabelTree_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest⟩
  let ρ : Env M 9 := ⟨fun i => [ω,P,κ,Q,T,F,p,D,G].get i,fun _ => ω⟩
  apply (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
  refine ob_closed_l Z ω ψ ρ (Fin.cases (ob_of_od_l Z ω ow)
    (Fin.cases (ob_of_od_l Z ω oP) (Fin.cases (ob_of_od_l Z ω ok)
    (Fin.cases (ob_of_od_l Z ω oQ) (Fin.cases (ob_of_od_l Z ω oT)
    (Fin.cases (ob_of_od_l Z ω oF) (Fin.cases (ob_of_od_l Z ω op)
    (Fin.cases (ob_of_od_l Z ω oD) (Fin.cases (ob_of_od_l Z ω oG)
    (fun i => i.elim0)))))))))) ?_
  intro R
  have law : ψ.denote ρ R ↔ GhLabelTree ω P κ Q T F p D G R := by
    simp only [ψ,schema_read,ghLabelTree_sat_l Z]
    rfl
  exact law.trans ⟨fun h => Z.1.eq_of_same_members R S (fun q => (h q).trans (tree q).symm),
    fun e => e.symm ▸ tree⟩

include Z in
theorem gh_label_branch (hw : M.IsOmega ω) (space : Fseq_space_d J ω D G)
    (tree : GhLabelTree (M := M) ω P κ Q T F p D G S)
    (xf : Fn0_d ω ω x) (tf : Fn0_d ω p t) (bf : Fn0_d ω D b) (zip : Td_zip_d x t b) :
    Branch_d G S b ↔ GhLabelRun (M := M) ω P κ Q T F x t := by
  have bx := fn0_function_l K bf
  rw [tree_branch_l J Z hw space bx]
  constructor
  · intro br n m s u U V a c suc sf sx uf ux su uv na mc active
    obtain ⟨k,sk,kw⟩ := hw.1.2 m (tf.bound_l mc).1
    have mk := sk.predecessor_mem
    have nk := ((hw.isOrdinal K).mem kw).transitive m mk n suc.predecessor_mem
    obtain ⟨r,rs,rc⟩ := br k kw
    obtain ⟨y,yf,yc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) kw
    obtain ⟨z,zf,zc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K tf) kw
    have rf := rc.isSetFunctionFromTo bx ((hw.isOrdinal K).transitive k kw)
    have run := ((tree r).mp rs).2 r (fun _ h => h) k y z (fn0_of_function_l K yf)
      (fn0_of_function_l K zf) (fn0_of_function_l K rf) (zip.restrict_l Z yc zc rc)
    have smaller {i v} (ik : M.mem i k) (vf : Fn0_d i ω v) (vx : M.MemberSubset v x) :
        M.MemberSubset v y := by
      intro d dv
      obtain ⟨j,ji,e,_,de⟩ := vf.1 d dv
      obtain ⟨l,le,ly⟩ := (yc.2 j e).mpr
        ⟨((hw.isOrdinal K).mem kw).transitive i ik j ji,d,de,vx d dv⟩
      exact kpair_unique_l M Z.1 le de ▸ ly
    exact run n m s u U V a c suc sf (smaller nk sf sx) uf (smaller mk uf ux)
      su uv ((zc.2 n a).mpr ⟨nk,na⟩) ((zc.2 m c).mpr ⟨mk,mc⟩) active
  · intro run k kw
    obtain ⟨r,rf,rc,_⟩ := ds_prefix_l J Z hw bx kw
    refine ⟨r,(tree r).mpr ⟨(space r).mpr ⟨k,kw,rf⟩,?_⟩,rc⟩
    intro q qr i y z yf zf qf yz n m s u U V a c suc sf sy uf uy su uv na mc
    have rb := (ds_restrict_iff_l J rf bx.1).mp rc
    obtain ⟨yx,zt⟩ := (Td_zip_d.subset_l Z yf zf qf yz zip).mp (fun d h => rb d (qr d h))
    have push {j v} (jv : Rd_entry_d j v z) : Rd_entry_d j v t :=
      jv.elim fun d h => ⟨d,h.1,zt d h.2⟩
    exact run n m s u U V a c suc sf (fun d h => yx d (sy d h)) uf (fun d h => yx d (uy d h))
      su uv (push na) (push mc)

include Z in
theorem gh_label_tree_sound {I C H : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d J ω) (indices : Fseq_space_d J ω ω I)
    (tab : Fn0_d I C F) (rows : ∀ s n U, M.mem n ω → Fn0_d n ω s → Rd_entry_d s U F →
      ∃ X, Rq_words_d n P X ∧ IsFilter_d (ℳ := M) X U)
    (hom : StrongPrefixHomogeneity Z ω P Q H T F)
    (pair : M.IsCartesianProduct J D ω p) (space : Fseq_space_d J ω D G)
    (tree : GhLabelTree (M := M) ω P κ Q T F p D G S) (xf : Fn0_d ω ω x)
    (neg : Tp_projection_d J ω ω D G S x) : ¬ Tp_projection_d J ω ω Q H T x := by
  intro pos
  obtain ⟨t,q,tf,qf,zip,br⟩ := (tp_zip_branch_l Z pair xf).mp neg
  have run := (gh_label_branch Z hw space tree xf tf qf zip).mp br
  obtain ⟨N,nf,read⟩ := gh_normalized_prefix_tower Z hw indices tab xf
  obtain ⟨coh,sec,complete⟩ := hom x xf pos N read
  refine gh_complete_no_labels Z hw dc nf (fun n U nu => ?_) coh complete tf (κ := κ) ?_
  · obtain ⟨nw,s,sf,_,su⟩ := (read n U).mp nu
    exact rows s n U nw sf su
  intro n m U V a c suc nu mv na mc
  obtain ⟨_,s,sf,sx,su⟩ := (read n U).mp nu
  obtain ⟨E,W,X,u,mw,ew,xs,uf,ux,tag⟩ := sec m (nf.bound_l mv).1
  obtain rfl := (fn0_function_l K nf).1.2 _ _ _ mw mv
  obtain ⟨_,v,vf,vx,vw⟩ := (read m W).mp mw
  obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K vf) (fn0_function_l K xf).1).mpr vx).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K uf) (fn0_function_l K xf).1).mpr ux)
  refine run n m s v U W a c suc sf sx vf vx su vw na mc ⟨E,ew,?_⟩
  intro r re
  obtain ⟨rx,h⟩ := (tag r).mp re
  exact ⟨(xs r).mp rx,h⟩

#print axioms gh_label_tree
#print axioms gh_label_tree_od
#print axioms gh_label_branch
#print axioms gh_label_tree_sound
end UltimateL.Intro.RankMarker
