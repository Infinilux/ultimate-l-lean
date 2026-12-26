import UltimateL_WoodinDerivedHCPointWitness
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTags
import YesMetaZFC.SetTheory.InnerModel.OD.Separation

/-! # The positive tree of an internal bundled scale
For Steel §8.3's relative-witness section, the input here is a graph
of ordinal-valued norm vectors and a sequential limit law. The positive
tree is a separation on the actual finite-word space, not an additional
assumption. Soundness constructs an internal sequence of real witnesses
from finite nodes using the model's selector. There is no bound on the
cardinality of the tree and no complement assertion. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section Syntax
variable {pc : OrderedPairConvention} (J₀ : pc.Interpretation M)
private set_predicate Scale_local_d / scale_local_m (C n b y) in M using J₀ :=
  ⟪∃ h r s, rd_entry0_sat_l(y,h,C) ∧ Formula.satisfies_isRestriction_iff(r,y,n) ∧
    Formula.satisfies_isRestriction_iff(s,h,n) ∧ Td_zip_d(r,s,b)⟫

private set_predicate Scale_node_d / scale_node_m (w U C b) in M using J₀ :=
  ⟪∃ n ∈ w, ∃ y ∈ U, Scale_local_d(C,n,b,y)⟫

private set_predicate Scale_sample_d / scale_sample_m (n q C y) in M using J₀ :=
  ⟪∃ b, Formula.satisfies_isRestriction_iff(b,q,n) ∧ Scale_local_d(C,n,b,y)⟫

private set_predicate Scale_chosen_d / scale_chosen_m (U C q g n y) in M using J₀ :=
  ⟪∃ V, (∀ z, z ∈ V ↔ z ∈ U ∧ Scale_sample_d(n,q,C,z)) ∧ y ∈ V ∧ rd_entry0_sat_l(V,y,g)⟫
end Syntax

/-- Only membership of the limiting real is needed for tree projection.
A standard norm scale supplies moreover inequalities for its value at
the limit; those inequalities are not postulated here. The internal
sequence has a real in the domain and a matching norm vector at each
successive length. -/
def ScaleLimitLaw (w κ U C : M.Domain) : Prop :=
  ∀ x h a : M.Domain, Fn0_d w w x → Fn0_d w κ h → Fn0_d w U a →
    (∀ n, M.mem n w → ∀ y, Rd_entry_d n y a →
      ∃ g, Rd_entry_d y g C ∧ ∀ i, M.mem i n → ∀ p q,
        Rd_entry_d i p x → Rd_entry_d i q h → Rd_entry_d i p y ∧ Rd_entry_d i q g) →
    M.mem x U

section Zip
variable (W : M.Models ZF)
local_alias "J₀" => kp_pair_l (ZF.modelsKP W)

include W in
private theorem scale_zip_projects {n A B x h b : M.Domain}
    (fx : Fn0_d n A x) (fh : Fn0_d n B h) (zip : Td_zip_d x h b) :
    M.IsLeftFunctionProjection J₀ x b n A := by
  refine ⟨fn0_function_l (ZF.modelsKP W) fx,fun i a => ⟨?_,?_⟩⟩
  · intro ia
    obtain ⟨v,_,iv⟩ := fh.2.1 i (fx.bound_l ia).1
    obtain ⟨p,pair⟩ := J₀.total a v
    exact ⟨p,v,(zip i p).mpr ⟨a,v,ia,iv,pair⟩,pair⟩
  · rintro ⟨p,u,ip,pr⟩
    obtain ⟨a',u',ia,_,pr'⟩ := (zip i p).mp ip
    exact (kpair_injective_l M pr' pr).1 ▸ ia
end Zip

include CM in
/-- Build the actual scale tree on (ω\timesκ), and recover an actual
domain point from every projection by the weak limit axiom. The ordinal
alphabet may be arbitrarily large. -/
theorem tree_of_internal_norm_vectors {w κ U C : M.Domain}
    (hw : M.IsOmega w)
    (values : ∀ x, M.mem x U → ∃ h, Rd_entry_d x h C)
    (typed : ∀ x h, M.mem x U → Rd_entry_d x h C → Fn0_d w w x ∧ Fn0_d w κ h)
    (lim : ScaleLimitLaw w κ U C) :
    ∃ Q F T : M.Domain, M.IsCartesianProduct I Q w κ ∧ Fseq_space_d I w Q F ∧ Tree_d F T ∧
      (∀ b, M.mem b T ↔ M.mem b F ∧ Scale_node_d I w U C b) ∧
      (∀ x, M.mem x U ↔ Tp_projection_d I w w Q F T x) := by
  let K := ZF.modelsKP Z
  have ow := hw.isOrdinal K
  obtain ⟨Q,pair⟩ := ZF.exists_cartesianProduct Z I w κ
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I Z hw Q
  obtainₛ T, nodes := ⟪b ∈ F | Scale_node_d(w,U,C,b)⟫ using I
  have tree : Tree_d F T := by
    refine ⟨fun b bt => ((nodes b).mp bt).1,fun b bt a af ab => ?_⟩
    obtain ⟨bf,n,nw,y,yU,h,r,s,yh,rx,sh,z⟩ := (nodes b).mp bt
    obtain ⟨k,kw,fa⟩ := (fs a).mp af
    obtain ⟨l,lw,fb⟩ := (fs b).mp bf
    obtain ⟨fy,fh⟩ := typed y h yU yh
    have fr := rx.isSetFunctionFromTo (fn0_function_l K fy) (ow.transitive.memberSubset nw)
    have sg := sh.isSetFunctionFromTo (fn0_function_l K fh) (ow.transitive.memberSubset nw)
    have same := z.length_l Z (fn0_of_function_l K fr) (fn0_of_function_l K sg) (fn0_of_function_l K fb)
    subst l
    have cut := (ds_restrict_iff_l I fa fb.1).mpr ab
    have kn : M.MemberSubset k n := fun i ik => by
      obtain ⟨p,_,ip⟩ := fa.2.2 i ik
      exact fb.input_mem_of_pairMember ((cut.2 i p).mp ip).2
    obtainₛ r', rcut := ⟪r ↾ k⟫ using I
    obtainₛ s', scut := ⟪s ↾ k⟫ using I
    have rr := rcut.isSetFunctionFromTo fr kn
    have ss := scut.isSetFunctionFromTo sg kn
    have ry : M.IsRestrictionOf I r' y k := (ds_restrict_iff_l I rr (fn0_function_l K fy).1).mpr
      (fun x hx => ((ds_restrict_iff_l I fr (fn0_function_l K fy).1).mp rx) x
        (((ds_restrict_iff_l I rr fr.1).mp rcut) x hx))
    have sy : M.IsRestrictionOf I s' h k := (ds_restrict_iff_l I ss (fn0_function_l K fh).1).mpr
      (fun x hx => ((ds_restrict_iff_l I sg (fn0_function_l K fh).1).mp sh) x
        (((ds_restrict_iff_l I ss sg.1).mp scut) x hx))
    exact (nodes a).mpr ⟨af,k,kw,y,yU,h,r',s',yh,ry,sy,z.restrict_l Z rcut scut cut⟩
  refine ⟨Q,F,T,pair,fs,tree,nodes,fun x => ⟨?_,?_⟩⟩
  · intro xu
    obtain ⟨h,xh⟩ := values x xu
    obtain ⟨fx,fh⟩ := typed x h xu xh
    obtain ⟨b,fb,zip⟩ := td_zip_exists_l Z pair fx fh
    have bf := fn0_function_l K fb
    refine ⟨b,bf,(tree_branch_l I Z hw fs bf).mpr ?_,scale_zip_projects Z fx fh zip⟩
    intro k kw
    have sub := ow.transitive.memberSubset kw
    obtainₛ p, pc := ⟪b ↾ k⟫ using I
    obtainₛ r, rc := ⟪x ↾ k⟫ using I
    obtainₛ s, sc := ⟪h ↾ k⟫ using I
    exact ⟨p,(nodes p).mpr ⟨(fs p).mpr ⟨k,kw,pc.isSetFunctionFromTo bf sub⟩,
      k,kw,x,xu,h,r,s,xh,rc,sc,zip.restrict_l Z rc sc pc⟩,pc⟩
  · rintro ⟨q,qf,qb,proj⟩
    obtain ⟨i,j,fi,fj,read⟩ := cl_pair_maps_l Z pair
    obtain ⟨x',xf,xr⟩ := ZF.fseq_compose_l I Z fi qf
    obtain ⟨h,hf,hr⟩ := ZF.fseq_compose_l I Z fj qf
    have fx := fn0_of_function_l K xf
    have fv := fn0_of_function_l K hf
    have zip := td_zip_of_recode_l Z pair fi fj read qf xr hr
    have px := scale_zip_projects Z fx fv zip
    have equal := xf.1.1.eq_of_pairMember_iff Z.1 proj.1.1.1 (fun i a => (px.2 i a).trans (proj.2 i a).symm)
    subst x'
    have sample {n} (nw : M.mem n w) : ∃ y, M.mem y U ∧ Scale_sample_d I n q C y := by
      obtain ⟨p,pt,u⟩ := (tree_branch_l I Z hw fs qf).mp qb n nw
      obtain ⟨_,k,kw,y,yu,loc⟩ := (nodes p).mp pt
      obtain ⟨g,r,s,yg,ry,sg,z⟩ := loc
      obtain ⟨fy,fg⟩ := typed y g yu yg
      have pf := u.isSetFunctionFromTo qf (ow.transitive.memberSubset nw)
      have rf := ry.isSetFunctionFromTo (fn0_function_l K fy) (ow.transitive.memberSubset kw)
      have sf := sg.isSetFunctionFromTo (fn0_function_l K fg) (ow.transitive.memberSubset kw)
      have equal := z.length_l Z (fn0_of_function_l K rf) (fn0_of_function_l K sf) (fn0_of_function_l K pf)
      subst k
      exact ⟨y,yu,p,u,g,r,s,yg,ry,sg,z⟩
    obtain ⟨g,select⟩ := ZFC.selector_l CM I U
    obtainₛ a, af, read := ⟪n ∈ w ↦ y ∈ U | Scale_chosen_d(U,C,q,g,n,y)⟫ using I
    case total =>
      intro n nw
      obtainₛ D, ds := ⟪y ∈ U | Scale_sample_d(n,q,C,y)⟫ using I
      obtain ⟨y,yu,smp⟩ := sample nw
      obtain ⟨v,m,gv,_⟩ := select D (fun v vd => ((ds v).mp vd).1) ⟨y,(ds y).mpr ⟨yu,smp⟩⟩
      exact ⟨v,D,ds,m,gv⟩
    case unique =>
      rintro n nw y y' ⟨D,ds,dy,gy⟩ ⟨V,vs,vy,gy'⟩
      have same := Z.1.eq_of_same_members D V fun z => (ds z).trans (vs z).symm
      subst V
      obtain ⟨v,_,_,uv⟩ := select D (fun v vd => ((ds v).mp vd).1) ⟨y,dy⟩
      exact (uv y dy gy).trans (uv y' vy gy').symm
    case bound =>
      rintro n y _ ⟨D,ds,dy,_⟩
      exact ((ds y).mp dy).1
    apply lim x h a fx fv (fn0_of_function_l K af)
    intro n nw y ny
    have yu := af.output_mem_of_pairMember ny
    obtain ⟨D,ds,dy,_⟩ := ((read n y).mp ny).2
    obtain ⟨b,bq,g,r,s,yg,ry,sg,z⟩ := ((ds y).mp dy).2
    obtain ⟨fy,fg⟩ := typed y g yu yg
    have rf := ry.isSetFunctionFromTo (fn0_function_l K fy) (ow.transitive.memberSubset nw)
    have sf := sg.isSetFunctionFromTo (fn0_function_l K fg) (ow.transitive.memberSubset nw)
    have bf := bq.isSetFunctionFromTo qf (ow.transitive.memberSubset nw)
    have sub := (ds_restrict_iff_l I bf qf.1).mp bq
    obtain ⟨rx,sh⟩ := (z.subset_l Z (fn0_of_function_l K rf) (fn0_of_function_l K sf)
      (fn0_of_function_l K bf) zip).mp sub
    have xc := (ds_restrict_iff_l I rf xf.1).mpr rx
    have hc := (ds_restrict_iff_l I sf hf.1).mpr sh
    refine ⟨g,yg,fun i ind p q ix ih => ?_⟩
    exact ⟨((ry.2 i p).mp ((xc.2 i p).mpr ⟨ind,ix⟩)).2,
      ((sg.2 i q).mp ((hc.2 i q).mpr ⟨ind,ih⟩)).2⟩


section Definability
variable (W : M.Models ZF)
local_alias "J₀" => kp_pair_l (ZF.modelsKP W)

private set_predicate Scale_graph_tree_d / scale_graph_tree_m (w κ C T) in M using W.1, J₀ :=
  ⟪∃ Q F, Formula.satisfies_isCartesianProduct_iff(Q,w,κ) ∧ fseq_space_sat_l(w,Q,F) ∧
    ∀ b, b ∈ T ↔ b ∈ F ∧ ∃ n ∈ w, ∃ y, Scale_local_d(C,n,b,y)⟫

/-- The tree's node-set is uniquely definable from the bundled norm
graph and the two ordinal indices. In particular OD of the graph gives
OD of the tree without an additional OD assumption about either the
domain or the finite-word space. This is not descent to a forcing ground. -/
theorem od_tree_of_norm_graph {w κ U C Q F T : M.Domain}
    (hw : M.IsOrdinal w) (oκ : M.IsOrdinal κ) (defC : Od_d (M:=M) C)
    (closedDomain : ∀ x h, Rd_entry_d x h C → M.mem x U)
    (pair : M.IsCartesianProduct J₀ Q w κ) (fs : Fseq_space_d J₀ w Q F)
    (nodes : ∀ b, M.mem b T ↔ M.mem b F ∧ Scale_node_d J₀ w U C b) :
    Od_d (M:=M) T := by
  let ψ : UnarySchema 3 := ⟨closedₛ scale_graph_tree_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun k => [w,κ,C].get k,fun _ => w⟩
  have define t : ψ.denote ρ t ↔ Scale_graph_tree_d W w κ C t := by
    simp only [ψ,schema_read,scale_graph_tree_sat_l W]
    rfl
  have unique t : ψ.denote ρ t ↔ t = T := by
    refine (define t).trans ⟨?_,?_⟩
    · rintro ⟨Q',F',p',f',nd⟩
      have eqQ := W.1.eq_of_same_members Q' Q (fun q => (p' q).trans (pair q).symm)
      subst Q'
      have eqF := W.1.eq_of_same_members F' F (fun b => (f' b).trans (fs b).symm)
      subst F'
      apply W.1.eq_of_same_members t T
      intro b
      refine (nd b).trans ((nodes b).trans (and_congr_right fun _ => ?_)).symm
      refine exists_congr fun n => and_congr_right fun _ => ?_
      exact ⟨fun ⟨y,yU,loc⟩ => ⟨y,loc⟩,fun ⟨y,loc⟩ =>
        ⟨y,(loc.elim fun h hs => hs.elim fun _ hr => hr.elim fun _ hy => closedDomain y h hy.1),loc⟩⟩
    · rintro rfl
      refine ⟨Q,F,pair,fs,fun b => (nodes b).trans (and_congr_right fun _ => ?_)⟩
      refine exists_congr fun n => and_congr_right fun _ => ?_
      exact ⟨fun ⟨y,yU,loc⟩ => ⟨y,loc⟩,fun ⟨y,loc⟩ =>
        ⟨y,(loc.elim fun h hs => hs.elim fun _ hr => hr.elim fun _ hy => closedDomain y h hy.1),loc⟩⟩
  obtain ⟨a,ha⟩ := ZF.exists_omega W
  have args : ∀ i, Ob_d a (ρ.bound i) :=
    Fin.cases (ob_of_od_l W a (od_ordinal_l W hw))
      (Fin.cases (ob_of_od_l W a (od_ordinal_l W oκ))
        (Fin.cases (ob_of_od_l W a defC) (fun i => i.elim0)))
  exact (ob_ordinal_parameter_l W (ha.isOrdinal (ZF.modelsKP W))).mp (ob_closed_l W a ψ ρ args unique)
end Definability

/-- This section predicate is the canonical relative-HC witness
test, rather than an externally supplied subset of the reals. -/
def CanonicalScaleSection (S w R A : M.Domain) (φ : HcTwoFormula 1) (x : M.Domain) : Prop :=
  M.mem x R ∧ ∃ B, Relative.La_d S B ∧ M.MemberSubset B R ∧
    φ.truth (Kh_counted_d w) A B (fun _ => x)

include CM in
/-- A conditional OD positive-tree assembly for Steel §8.3's actual
set-witness predicate. The inputs are an OD norm graph, its exact domain
and a weak limit law in this ambient ZFC model. The proof constructs the
node set and proves OD and exact projection. It assumes neither a tree
nor an absolute complement. -/
theorem od_scale_tree_for_canonical_witness
    {S w R A κ H : M.Domain} (hw : M.IsOmega w) (oκ : M.IsOrdinal κ)
    (aL : Relative.La_d S A) (φ : HcTwoFormula 1) (defH : Od_d (M:=M) H)
    (dom : ∀ x, (∃ h, Rd_entry_d x h H) ↔ CanonicalScaleSection S w R A φ x)
    (typed : ∀ x h, Rd_entry_d x h H → Fn0_d w w x ∧ Fn0_d w κ h)
    (lim : ∀ x h a V : M.Domain, Fn0_d w w x → Fn0_d w κ h → Fn0_d w V a →
      (∀ i y, Rd_entry_d i y a → CanonicalScaleSection S w R A φ y) →
      (∀ n, M.mem n w → ∀ y, Rd_entry_d n y a →
        ∃ g, Rd_entry_d y g H ∧ ∀ i, M.mem i n → ∀ p q,
          Rd_entry_d i p x → Rd_entry_d i q h → Rd_entry_d i p y ∧ Rd_entry_d i q g) →
      CanonicalScaleSection S w R A φ x) :
    ∃ Q F T : M.Domain, M.IsCartesianProduct I Q w κ ∧ Fseq_space_d I w Q F ∧ Tree_d F T ∧
      Od_d (M:=M) T ∧ (∀ x, Tp_projection_d I w w Q F T x ↔ CanonicalScaleSection S w R A φ x) := by
  obtain ⟨U,read⟩ := hc_relative_witness_section Z (R:=R) (ω:=w) aL φ
  have values x (xu : M.mem x U) := (dom x).mpr ((read x).mp xu)
  have law : ScaleLimitLaw w κ U H := by
    intro x h a fx fh fa loc
    exact (read x).mpr (lim x h a U fx fh fa (fun i y iy => (read y).mp (fa.bound_l iy).2) loc)
  obtain ⟨Q,F,T,pair,fs,tree,nodes,proj⟩ :=
    tree_of_internal_norm_vectors CM hw values (fun x h _ g => typed x h g) law
  have od := od_tree_of_norm_graph Z (hw.isOrdinal (ZF.modelsKP Z)) oκ defH
    (fun x h xh => (read x).mpr ((dom x).mp ⟨h,xh⟩)) pair fs nodes
  exact ⟨Q,F,T,pair,fs,tree,od,fun x => (proj x).symm.trans (read x)⟩

#print axioms od_tree_of_norm_graph
#print axioms od_scale_tree_for_canonical_witness
#print axioms tree_of_internal_norm_vectors
end UltimateL.Intro.WeakCollapse
