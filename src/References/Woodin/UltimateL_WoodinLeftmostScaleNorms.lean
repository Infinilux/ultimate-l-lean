import UltimateL_WoodinHCChartLeastStep
import UltimateL_WoodinCoordinateScaleClosure

/-! # Actual leftmost-branch norm values in ZF

For one ordinal tree the choice of the branch in Steel §7.3 is
deterministic. The function sending a point of the projection to the
ordinal coordinates of its leftmost branch exists by Replacement.
When the tree is OD, the norm-vector graph is OD. The stabilization
law is a closed-graph argument on literal finite approximations, and
does not need a negative tree, determinacy, or choice in the model.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Relative
open UltimateL.Intro.RankMarker UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate LeftNorm_d / leftNorm_m (w κ Q F T x h) in M using Z, Z.1, I :=
  ⟪fn0_sat_l(w,κ,h) ∧ ∃ b, ghChartLeftmost_sat_l(w,Q,F,T,x,b) ∧ Td_zip_d(x,h,b)⟫

private set_predicate LeftNormGraph_d / leftNormGraph_m (w κ T G) in M using Z, Z.1, I :=
  ⟪∃ Q F, Formula.satisfies_isCartesianProduct_iff(Q,w,κ) ∧ fseq_space_sat_l(w,Q,F) ∧
    Formula.satisfies_isRelation_iff(G) ∧
    ∀ x h, rd_entry0_sat_l(x,h,G) ↔ LeftNorm_d(w,κ,Q,F,T,x,h)⟫

include Z in
private theorem left_norm_value_exists {w κ Q F T x : M.Domain}
    (hw : M.IsOmega w) (oκ : M.IsOrdinal κ) (pair : M.IsCartesianProduct I Q w κ)
    (fs : Fseq_space_d I w Q F) (hit : Tp_projection_d I w w Q F T x) :
    ∃ h, LeftNorm_d Z w κ Q F T x h := by
  obtain ⟨b,left⟩ := gh_chart_leftmost_exists Z hw oκ pair fs hit
  obtain ⟨h,right⟩ := tp_right_l I Z pair left.1.1
  have zip : Td_zip_d x h b := by
    intro i p
    constructor
    · intro ip
      obtain ⟨a,_,v,_,av⟩ := (pair p).mp (left.1.1.output_mem_of_pairMember ip)
      exact ⟨a,v,(left.1.2.2.2 i a).mpr ⟨p,v,ip,av⟩,(right.2 i v).mpr ⟨p,a,ip,av⟩,av⟩
    · rintro ⟨a,v,ia,iv,av⟩
      obtain ⟨p',v',ip',av'⟩ := (left.1.2.2.2 i a).mp ia
      obtain ⟨p'',a',ip'',av''⟩ := (right.2 i v).mp iv
      obtain rfl := left.1.1.1.2 i p'' p' ip'' ip'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M av'' av'
      exact kpair_unique_l M Z.1 av av' ▸ ip'
  exact ⟨h,fn0_of_function_l K right.1,b,left,zip⟩

include Z in
private theorem left_norm_value_unique {w κ Q F T x h g : M.Domain}
    (hw : M.IsOmega w) (oκ : M.IsOrdinal κ) (pair : M.IsCartesianProduct I Q w κ)
    (hh : LeftNorm_d Z w κ Q F T x h) (hg : LeftNorm_d Z w κ Q F T x g) : h = g := by
  obtain ⟨hf,b,bl,bz⟩ := hh
  obtain ⟨gf,c,cl,cz⟩ := hg
  obtain rfl := gh_chart_leftmost_unique Z hw oκ pair bl cl
  have one {i v : M.Domain} (iv : Rd_entry_d i v h) : Rd_entry_d i v g := by
    obtain ⟨a,_,ia⟩ := bl.1.2.2.1.2.2 i (hf.bound_l iv).1
    obtain ⟨p,ap⟩ := I.total a v
    obtain ⟨a',v',_,iv',ap'⟩ := (cz i p).mp ((bz i p).mpr ⟨a,v,ia,iv,ap⟩)
    exact (kpair_injective_l M ap' ap).2 ▸ iv'
  have other {i v : M.Domain} (iv : Rd_entry_d i v g) : Rd_entry_d i v h := by
    obtain ⟨a,_,ia⟩ := bl.1.2.2.1.2.2 i (gf.bound_l iv).1
    obtain ⟨p,ap⟩ := I.total a v
    obtain ⟨a',v',_,iv',ap'⟩ := (bz i p).mp ((cz i p).mpr ⟨a,v,ia,iv,ap⟩)
    exact (kpair_injective_l M ap' ap).2 ▸ iv'
  exact (fn0_function_l K hf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K gf).1.1
    (fun _ _ => ⟨one,other⟩)

include Z in
/-- The right coordinates of the actual leftmost branch over each
point form one internal function graph. OD is transferred from the
given tree (not assumed for its projection or its branches). -/
theorem leftmost_norm_vector_graph {w κ Q F T : M.Domain}
    (hw : M.IsOmega w) (oκ : M.IsOrdinal κ) (pair : M.IsCartesianProduct I Q w κ)
    (fs : Fseq_space_d I w Q F) :
    ∃ U G : M.Domain, M.IsSetRelation I G ∧
      (∀ x, M.mem x U ↔ Tp_projection_d I w w Q F T x) ∧
      (∀ x h, Rd_entry_d x h G ↔ LeftNorm_d Z w κ Q F T x h) ∧
      (Od_d (M:=M) T → Od_d (M:=M) G) := by
  obtain ⟨R,reals⟩ := ZF.exists_functionSpace Z I w w
  obtain ⟨Y,values⟩ := ZF.exists_functionSpace Z I w κ
  obtainₛ U, domain := ⟪x ∈ R | Tp_projection_d(w,w,Q,F,T,x)⟫ using I
  have readU x : M.mem x U ↔ Tp_projection_d I w w Q F T x :=
    (domain x).trans ⟨And.right,fun hit => ⟨(reals x).mpr (hit.elim fun _ h => h.2.2.1),hit⟩⟩
  letₛ G := ⟪x ∈ U ↦ h ∈ Y | LeftNorm_d(w,κ,Q,F,T,x,h)⟫ using I with gf, graph
  case total =>
    rintro x xu
    exact left_norm_value_exists Z hw oκ pair fs ((readU x).mp xu)
  case unique => exact fun _ _ _ _ => left_norm_value_unique Z hw oκ pair
  case bound => exact fun _ h _ hh => (values h).mpr (fn0_function_l K hh.1)
  have readG x h : Rd_entry_d x h G ↔ LeftNorm_d Z w κ Q F T x h :=
    (graph x h).trans ⟨And.right,fun law => ⟨(readU x).mpr (law.elim fun _ t =>
      t.elim fun b hb => ⟨b,hb.1.1⟩),law⟩⟩
  refine ⟨U,G,gf.1.1,readU,readG,fun tod => ?_⟩
  let φ : UnarySchema 3 := ⟨closedₛ leftNormGraph_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [w,κ,T].get i,fun _ => w⟩
  have describe S : φ.denote ρ S ↔ LeftNormGraph_d Z w κ T S := by
    simp only [φ,schema_read,leftNormGraph_sat_l Z]
    rfl
  have unique S : φ.denote ρ S ↔ S = G := by
    refine (describe S).trans ⟨?_,?_⟩
    · rintro ⟨Q',F',p',f',rel,rd⟩
      obtain rfl : Q' = Q := Z.1.eq_of_same_members _ _ (fun a => (p' a).trans (pair a).symm)
      obtain rfl : F' = F := Z.1.eq_of_same_members _ _ (fun a => (f' a).trans (fs a).symm)
      exact rel.eq_of_pairMember_iff Z.1 gf.1.1 (fun x h => (rd x h).trans (readG x h).symm)
    · rintro rfl
      exact ⟨Q,F,pair,fs,gf.1.1,readG⟩
  exact (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_closed_l Z w φ ρ (Fin.cases (ob_ordinal_l Z w (hw.isOrdinal K))
      (Fin.cases (ob_ordinal_l Z w oκ) (Fin.cases (ob_of_od_l Z w tod) (fun i => i.elim0)))) unique)

include Z in
/-- Matching the right digits of selected branches on arbitrarily long
prefixes produces an actual limit branch. This is the diagonal form of
the scale membership axiom, not just a statement about old reals. -/
theorem leftmost_norm_diagonal_law {w κ Q F T U G : M.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct I Q w κ)
    (fs : Fseq_space_d I w Q F)
    (readU : ∀ x, M.mem x U ↔ Tp_projection_d I w w Q F T x)
    (readG : ∀ x h, Rd_entry_d x h G ↔ LeftNorm_d Z w κ Q F T x h) :
    ScaleLimitLaw w κ U G := by
  intro x h a fx fh fa diag
  obtain ⟨b,bf,zip⟩ := td_zip_exists_l Z pair fx fh
  have f := fn0_function_l K bf
  have wx := hw.isOrdinal K
  have bt : Branch_d F T b := by
    apply (tree_branch_l I Z hw fs f).mpr
    intro n nw
    obtainₛ p, pr := ⟪b ↾ n⟫ using I
    have pf := pr.isSetFunctionFromTo f (wx.transitive.memberSubset nw)
    obtain ⟨y,_,ay⟩ := fa.2.1 n nw
    obtain ⟨g,yg,loc⟩ := diag n nw y ay
    obtain ⟨_,c,cB,cz⟩ := (readG y g).mp yg
    have pc : M.MemberSubset p c := by
      intro d dp
      obtain ⟨i,k,cd⟩ := pf.1.1 d dp
      have ik : Rd_entry_d i k p := ⟨d,cd,dp⟩
      obtain ⟨in',ib⟩ := (pr.2 i k).mp ik
      obtain ⟨u,v,iu,iv,uv⟩ := (zip i k).mp ib
      obtain ⟨j,jk,dc⟩ := (cz i k).mpr (let h' := loc i in' u v iu iv; ⟨u,v,h'.1,h'.2,uv⟩)
      exact kpair_unique_l M Z.1 jk cd ▸ dc
    exact ⟨p,cB.1.2.1 p ((fs p).mpr ⟨n,nw,pf⟩) pc,pr⟩
  have proj : M.IsLeftFunctionProjection I x b w w := by
    refine ⟨fn0_function_l K fx,fun i u => ⟨?_,?_⟩⟩
    · intro iu
      obtain ⟨v,_,iv⟩ := fh.2.1 i (fx.bound_l iu).1
      obtain ⟨p,up⟩ := I.total u v
      exact ⟨p,v,(zip i p).mpr ⟨u,v,iu,iv,up⟩,up⟩
    · rintro ⟨p,v,ip,up⟩
      obtain ⟨u',v',iu,_,up'⟩ := (zip i p).mp ip
      exact (kpair_injective_l M up' up).1 ▸ iu
  exact (readU x).mpr ⟨b,f,bt,proj⟩

include Z in
/-- One actual set of norm vectors for the projection of an OD ordinal
tree, together with its eventual coordinate limit law in native ZF.
Use scale_limit_of_same_reals to transport that law to a ZFC outer
model without assuming its ordinal vectors belong to this model. -/
theorem od_leftmost_norms_for_ordinal_tree {w κ Q F T : M.Domain}
    (hw : M.IsOmega w) (oκ : M.IsOrdinal κ) (pair : M.IsCartesianProduct I Q w κ)
    (fs : Fseq_space_d I w Q F) (od : Od_d (M:=M) T) :
    ∃ U G : M.Domain, M.IsSetRelation I G ∧ Od_d (M:=M) G ∧
      (∀ x, M.mem x U ↔ Tp_projection_d I w w Q F T x) ∧
      (∀ x, M.mem x U ↔ ∃ h, Rd_entry_d x h G) ∧
      (∀ x h, Rd_entry_d x h G → Fn0_d w w x ∧ Fn0_d w κ h) ∧
      ScaleCoordinateLimit w κ U G := by
  obtain ⟨U,G,rel,readU,readG,odG⟩ := leftmost_norm_vector_graph Z hw oκ pair fs
  have total x (xu : M.mem x U) : ∃ h, Rd_entry_d x h G :=
    (left_norm_value_exists Z hw oκ pair fs ((readU x).mp xu)).imp (fun h hh => (readG x h).mpr hh)
  have law := scale_coordinate_limit_of_diagonal Z hw (U:=U) (G:=G)
    (fun x h g xh xg => left_norm_value_unique Z hw oκ pair ((readG x h).mp xh) ((readG x g).mp xg))
    (fun x h xh => ((readG x h).mp xh).1) total (leftmost_norm_diagonal_law Z hw pair fs readU readG)
  refine ⟨U,G,rel,odG od,readU,fun x => ⟨total x,?_⟩,?_ ,law⟩
  · rintro ⟨h,xh⟩
    obtain ⟨_,b,l,_⟩ := (readG x h).mp xh
    exact (readU x).mpr ⟨b,l.1⟩
  · intro x h xh
    obtain ⟨fh,b,l,_⟩ := (readG x h).mp xh
    exact ⟨fn0_of_function_l K l.1.2.2.1,fh⟩

include Z in
/-- The same canonical graph is a total function on the projection
without any definability hypothesis on the ordinal tree. This exposes
the native source for finite lexical norm ranks. -/
theorem leftmost_norm_vector_function_with_read {w κ Q F T : M.Domain}
    (hw : M.IsOmega w) (oκ : M.IsOrdinal κ) (pair : M.IsCartesianProduct I Q w κ)
    (fs : Fseq_space_d I w Q F) :
    ∃ U G Y, M.IsFunctionSpace I Y w κ ∧ M.IsSetFunctionFromTo I G U Y ∧
      (∀ x, M.mem x U ↔ Tp_projection_d I w w Q F T x) ∧ ScaleCoordinateLimit w κ U G ∧
      (∀ x h, Rd_entry_d x h G ↔ LeftNorm_d Z w κ Q F T x h) := by
  obtain ⟨U,G,rel,readU,readG,_⟩ := leftmost_norm_vector_graph Z hw oκ pair fs
  obtain ⟨Y,space⟩ := ZF.exists_functionSpace Z I w κ
  have total x (xu : M.mem x U) : ∃ h, Rd_entry_d x h G :=
    (left_norm_value_exists Z hw oκ pair fs ((readU x).mp xu)).imp (fun h hh => (readG x h).mpr hh)
  have fn : M.IsSetFunction I G := ⟨rel,fun x f g xf xg =>
    left_norm_value_unique Z hw oκ pair ((readG x f).mp xf) ((readG x g).mp xg)⟩
  have only x h (xh : Rd_entry_d x h G) : M.mem x U := by
    obtain ⟨_,b,chosen,_⟩ := (readG x h).mp xh
    exact (readU x).mpr ⟨b,chosen.1⟩
  have out x h (xh : Rd_entry_d x h G) := (space h).mpr (fn0_function_l K ((readG x h).mp xh).1)
  refine ⟨U,G,Y,space,⟨fn,fun x => ⟨total x,fun ⟨h,xh⟩ => only x h xh⟩,?_⟩,readU,?_,readG⟩
  · intro x xu
    obtain ⟨h,xh⟩ := total x xu
    exact ⟨h,out x h xh,xh⟩
  · exact scale_coordinate_limit_of_diagonal Z hw (U:=U) (G:=G)
      (fun x h g xh xg => fn.2 x h g xh xg) (fun x h xh => ((readG x h).mp xh).1)
      total (leftmost_norm_diagonal_law Z hw pair fs readU readG)

include Z in
theorem leftmost_norm_vector_function {w κ Q F T : M.Domain}
    (hw : M.IsOmega w) (oκ : M.IsOrdinal κ) (pair : M.IsCartesianProduct I Q w κ)
    (fs : Fseq_space_d I w Q F) :
    ∃ U G Y, M.IsFunctionSpace I Y w κ ∧ M.IsSetFunctionFromTo I G U Y ∧
      (∀ x, M.mem x U ↔ Tp_projection_d I w w Q F T x) ∧ ScaleCoordinateLimit w κ U G := by
  obtain ⟨U,G,Y,ws,fn,read,scale,_⟩ := leftmost_norm_vector_function_with_read Z hw oκ pair fs
  exact ⟨U,G,Y,ws,fn,read,scale⟩

#print axioms leftmost_norm_vector_function_with_read
#print axioms leftmost_norm_vector_function
#print axioms leftmost_norm_vector_graph
#print axioms leftmost_norm_diagonal_law
#print axioms od_leftmost_norms_for_ordinal_tree
end UltimateL.Intro.WeakCollapse
