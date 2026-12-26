import UltimateL_WoodinLeftmostScaleNorms
import YesMetaZFC.SetTheory.Ord.Code.SquareCertificate
import YesMetaZFC.SetTheory.LargeCardinal.Game.ShiftedProjection

/-! # A native OD scale from an ordinal-indexed cover by local trees

This is the positive assembly from a single actual OD family, not an
assumption that one member of the family covers the section. The tags
are ordinal-pair codes. A branch through the sum must carry the same
tag in all its nonempty prefixes, hence really uses one family member.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Relative
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

section Syntax
variable (J : kpair_convention_l.Interpretation M)
private set_predicate OrdTagDecode_d / ordTagDecode_m (P d u v) in M using J :=
  ⟪∃ a i b c p, kpair0_sat_l(u,a,c) ∧ kpair0_sat_l(v,a,b) ∧
    kpair0_sat_l(p,i,b) ∧ p ∈ P ∧ rd_entry0_sat_l(p,c,d)⟫

private set_predicate OrdTagEncode_d / ordTagEncode_m (P d i v u) in M using J :=
  ⟪∃ a b c p, kpair0_sat_l(u,a,c) ∧ kpair0_sat_l(v,a,b) ∧
    kpair0_sat_l(p,i,b) ∧ p ∈ P ∧ rd_entry0_sat_l(p,c,d)⟫

private set_predicate OrdTagMarked_d / ordTagMarked_m (d i p) in M using J :=
  ⟪∀ e ∈ p, ∃ n u a c b t, kpair0_sat_l(e,n,u) ∧ kpair0_sat_l(u,a,c) ∧
    kpair0_sat_l(t,i,b) ∧ rd_entry0_sat_l(t,c,d)⟫

-- D is the ordinal-square certificate; d is the actual letter decoding.
private set_predicate OrdTagNodeCore_d / ordTagNodeCore_m (D d G p) in M using J :=
  ⟪∃ i T, rd_entry0_sat_l(i,T,G) ∧ OrdTagMarked_d(D,i,p) ∧ ∃ q ∈ T, Fseq_recode_d(d,p,q)⟫
end Syntax

include Z in
private theorem ordinal_square_inj {κ P η D : M.Domain} (s : Oc_square_d κ P η D) :
    M.IsSetInjectionFromTo I D P η := by
  obtain ⟨R,order,collapse,_⟩ := s.collapse_l Z
  exact ⟨fn0_function_l K s.2.2.2.1,collapse.isSetInjective Z I (order.isSetCodedWellOrder Z s.1)⟩

include Z in
private theorem ordinal_tag_decoder {w κ η P D X Y : M.Domain} (s : Oc_square_d κ P η D)
    (source : M.IsCartesianProduct I X w κ) (target : M.IsCartesianProduct I Y w η) :
    ∃ d, M.IsSetFunctionFromTo I d Y X ∧
      ∀ u v, Rd_entry_d u v d ↔ M.mem u Y ∧ OrdTagDecode_d P D u v := by
  have inj := ordinal_square_inj Z s
  obtainₛ (point) d, fn, edges := ⟪u ∈ Y ↦ v ∈ X | OrdTagDecode_d(P,D,u,v)⟫ using I
  case value =>
    intro u uy
    obtain ⟨a,aw,c,cη,ac⟩ := (target u).mp uy
    obtain ⟨p,pP,pc⟩ := s.2.2.2.2.1 c cη
    obtain ⟨i,_,b,bκ,ib⟩ := s.2.1.1 p pP
    obtain ⟨v,av⟩ := I.total a b
    refine ⟨v,(source v).mpr ⟨a,aw,b,bκ,av⟩,⟨a,i,b,c,p,ac,av,ib,pP,pc⟩,?_⟩
    rintro v' ⟨a',i',b',c',p',ac',av',ib',_,pc'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ac ac'
    obtain rfl := inj.2 p p' c pc pc'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ib ib'
    exact kpair_unique_l M Z.1 av av'
  exact ⟨d,fn,edges⟩

include Z in
private theorem ordinal_tag_encoder {w κ η P D X Y i : M.Domain} (s : Oc_square_d κ P η D)
    (ik : M.mem i κ) (source : M.IsCartesianProduct I X w κ) (target : M.IsCartesianProduct I Y w η) :
    ∃ l, M.IsSetFunctionFromTo I l X Y ∧
      ∀ v u, Rd_entry_d v u l ↔ M.mem v X ∧ OrdTagEncode_d P D i v u := by
  have inj := ordinal_square_inj Z s
  have grid := (oc_grid_read_l Z.1 (KP.exists_pair K)).mp s.2.1
  obtainₛ (point) l, fn, edges := ⟪v ∈ X ↦ u ∈ Y | OrdTagEncode_d(P,D,i,v,u)⟫ using I
  case value =>
    intro v vx
    obtain ⟨a,aw,b,bκ,av⟩ := (source v).mp vx
    obtain ⟨p,pair⟩ := I.total i b
    have pP := (grid p).mpr ⟨i,ik,b,bκ,pair⟩
    obtain ⟨c,cη,pc⟩ := inj.1.2.2 p pP
    obtain ⟨u,uc⟩ := I.total a c
    refine ⟨u,(target u).mpr ⟨a,aw,c,cη,uc⟩,⟨a,b,c,p,uc,av,pair,pP,pc⟩,?_⟩
    rintro u' ⟨a',b',c',p',uc',av',pair',_,pc'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M av av'
    obtain rfl := kpair_unique_l M Z.1 pair pair'
    obtain rfl := inj.1.1.2 p c c' pc pc'
    exact kpair_unique_l M Z.1 uc uc'
  exact ⟨l,fn,edges⟩

include Z in
private theorem tag_keeps_left {w κ X Y d p q x : M.Domain}
    (prod : M.IsCartesianProduct I X w κ) (fd : M.IsSetFunctionFromTo I d X Y)
    (fp : M.IsSetFunctionFromTo I p w X) (rec : Fseq_recode_d I d p q)
    (left : M.IsLeftFunctionProjection I x p w w)
    (keep : ∀ a b, Rd_entry_d a b d → ∀ z v, KPair_d M a z v → ∃ v', KPair_d M b z v') :
    M.IsLeftFunctionProjection I x q w w := by
  refine ⟨left.1,fun n z => ⟨?_,?_⟩⟩
  · intro nz
    obtain ⟨a,v,na,av⟩ := (left.2 n z).mp nz
    obtain ⟨b,_,ab⟩ := fd.2.2 a (fp.output_mem_of_pairMember na)
    obtain ⟨v',bv'⟩ := keep a b ab z v av
    exact ⟨b,v',(rec.2 n b).mpr ⟨a,na,ab⟩,bv'⟩
  · rintro ⟨b,v,nb,bv⟩
    obtain ⟨a,na,ab⟩ := (rec.2 n b).mp nb
    obtain ⟨z',_,v',_,av'⟩ := (prod a).mp (fp.output_mem_of_pairMember na)
    obtain ⟨c,bc⟩ := keep a b ab z' v' av'
    exact (left.2 n z).mpr ⟨a,v',na,(kpair_injective_l M bc bv).1 ▸ av'⟩

include Z in
private theorem tag_unique {κ P η D i j p : M.Domain} (s : Oc_square_d κ P η D)
    (ip : OrdTagMarked_d D i p) (jp : OrdTagMarked_d D j p)
    (positive : ∃ e, M.mem e p) : i = j := by
  obtain ⟨e,ep⟩ := positive
  obtain ⟨n,u,a,c,b,t,nu,uc,tb,tc⟩ := ip e ep
  obtain ⟨n',u',a',c',b',t',nu',uc',tb',tc'⟩ := jp e ep
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M nu nu'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M uc uc'
  obtain rfl := (ordinal_square_inj Z s).2 t t' c tc tc'
  exact (kpair_injective_l M tb tb').1

include Z in
/-- The projection of a tagged sum is exactly the union of the local
projections. No branch can drift between the local trees. The node
definition is uniform in the given family and the canonical decoder. -/
theorem ordinal_tagged_tree_sum {w κ η P D X Y F F' H d : M.Domain}
    (hw : M.IsOmega w) (s : Oc_square_d κ P η D)
    (source : M.IsCartesianProduct I X w κ) (target : M.IsCartesianProduct I Y w η)
    (fs : Fseq_space_d I w X F) (fy : Fseq_space_d I w Y F')
    (family : M.IsSetFunction I H)
    (index : ∀ i T, Rd_entry_d i T H → M.mem i κ)
    (trees : ∀ i T, Rd_entry_d i T H → Tree_d F T)
    (fd : M.IsSetFunctionFromTo I d Y X)
    (ed : ∀ u v, Rd_entry_d u v d ↔ M.mem u Y ∧ OrdTagDecode_d P D u v) :
    ∃ W, Tree_d F' W ∧ (∀ p, M.mem p W ↔ M.mem p F' ∧ OrdTagNodeCore_d I D d H p) ∧
      ∀ x, Tp_projection_d I w w Y F' W x ↔ ∃ i T, Rd_entry_d i T H ∧ Tp_projection_d I w w X F T x := by
  obtainₛ W, nodes := ⟪p ∈ F' | OrdTagNodeCore_d(D,d,H,p)⟫ using I
  have keep {u v z t} (uv : Rd_entry_d u v d) (p : KPair_d M u z t) :
      ∃ t', KPair_d M v z t' := by
    obtain ⟨a,_,b,c,_,uc,ab,_,_,_⟩ := ((ed u v).mp uv).2
    exact ⟨b,(kpair_injective_l M uc p).1 ▸ ab⟩
  have tree : Tree_d F' W := by
    refine ⟨fun p pw => ((nodes p).mp pw).1,fun p pw q qf qp => ?_⟩
    obtain ⟨pf,i,T,iT,mark,hit⟩ := (nodes p).mp pw
    obtain ⟨U,pull⟩ := tr_pull_exists_l I Z d F' T
    have u := pull.tree_l I Z fd fy fs (trees i T iT)
    have qp' := u.2 p ((pull p).mpr ⟨pf,hit⟩) q qf qp
    exact (nodes q).mpr ⟨qf,i,T,iT,(fun e eq => mark e (qp e eq)),((pull q).mp qp').2⟩
  refine ⟨W,tree,nodes,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨p,pf,pb,left⟩
    obtain ⟨z,_,zw⟩ := hw.1.1
    obtain ⟨n,sn,nw⟩ := hw.1.2 z zw
    obtain ⟨u,uf,ru,_⟩ := ds_prefix_l I Z hw pf nw
    have up := (ds_restrict_iff_l I uf pf.1).mp ru
    have uY := (fy u).mpr ⟨n,nw,uf⟩
    obtain ⟨v,_,e,_,eu⟩ := uf.2.2 z sn.predecessor_mem
    obtain ⟨_,i,T,iT,um,uh⟩ := (nodes u).mp (pb u uY up)
    obtain ⟨V,pull⟩ := tr_pull_exists_l I Z d F' T
    have vt := pull.tree_l I Z fd fy fs (trees i T iT)
    have uV := (pull u).mpr ⟨uY,uh⟩
    obtain ⟨q,qf,rec⟩ := ZF.fseq_compose_l I Z fd pf
    refine ⟨i,T,iT,q,qf,(pull.branch_l I Z hw fd fy fs pf rec).mp ?_,
      tag_keeps_left Z target fd pf rec left (fun _ _ h _ _ p => keep h p)⟩
    intro t tf tp
    obtain ⟨k,kw,kf⟩ := (fy t).mp tf
    rcases ds_prefix_compare_l I Z.1 (hw.isOrdinal K) nw kw uf kf pf.1 up tp with ut | tu
    · obtain ⟨_,j,S,jS,tm,th⟩ := (nodes t).mp (pb t tf tp)
      obtain rfl := tag_unique Z s um (fun e eu => tm e (ut e eu)) ⟨e,eu⟩
      obtain rfl := family.2 i S T jS iT
      exact (pull t).mpr ⟨tf,th⟩
    · exact vt.2 u uV t tf tu
  · rintro ⟨i,T,iT,q,qf,qb,left⟩
    obtain ⟨l,lf,el⟩ := ordinal_tag_encoder Z s (index i T iT) source target
    obtain ⟨p,pf,enc⟩ := ZF.fseq_compose_l I Z lf qf
    have inv {v u} (vu : Rd_entry_d v u l) : Rd_entry_d u v d := by
      obtain ⟨a,b,c,t,uc,ab,tb,tp,tc⟩ := ((el v u).mp vu).2
      exact (ed u v).mpr ⟨lf.output_mem_of_pairMember vu,a,i,b,c,t,uc,ab,tb,tp,tc⟩
    have dec : Fseq_recode_d I d p q := by
      refine ⟨qf.1.1,fun n v => ⟨?_,?_⟩⟩
      · intro nv
        obtain ⟨u,_,vu⟩ := lf.2.2 v (qf.output_mem_of_pairMember nv)
        exact ⟨u,(enc.2 n u).mpr ⟨v,nv,vu⟩,inv vu⟩
      · rintro ⟨u,nu,uv⟩
        obtain ⟨v',nv',vu⟩ := (enc.2 n u).mp nu
        exact fd.1.2 u v' v (inv vu) uv ▸ nv'
    obtain ⟨V,pull⟩ := tr_pull_exists_l I Z d F' T
    have pv := (pull.branch_l I Z hw fd fy fs pf dec).mpr qb
    refine ⟨p,pf,?_,tag_keeps_left Z source lf qf enc left ?_⟩
    · intro t tf tp
      refine (nodes t).mpr ⟨tf,i,T,iT,?_ ,((pull t).mp (pv t tf tp)).2⟩
      intro e et
      obtain ⟨n,u,nu⟩ := pf.1.1 e (tp e et)
      obtain ⟨v,_,vu⟩ := (enc.2 n u).mp ⟨e,nu,tp e et⟩
      obtain ⟨a,b,c,r,uc,_,rb,_,rc⟩ := ((el v u).mp vu).2
      exact ⟨n,u,a,c,b,r,nu,uc,rb,rc⟩
    · intro v u vu z b vb
      obtain ⟨a,_,c,_,uc,av,_,_,_⟩ := ((el v u).mp vu).2
      exact ⟨c,(kpair_injective_l M av vb).1 ▸ uc⟩

private set_predicate OrdSumDefinition_d / ordSumDefinition_m (w κ η H W) in M using Z, Z.1, K, I :=
  ⟪∃ P D Y F d, Oc_square_d(κ,P,η,D) ∧
    Formula.satisfies_isCartesianProduct_iff(Y,w,η) ∧ fseq_space_sat_l(w,Y,F) ∧
    Formula.satisfies_isRelation_iff(d) ∧
    (∀ u v, rd_entry0_sat_l(u,v,d) ↔ u ∈ Y ∧ OrdTagDecode_d(P,D,u,v)) ∧
    ∀ p, p ∈ W ↔ p ∈ F ∧ OrdTagNodeCore_d(D,d,H,p)⟫

include Z in
private theorem square_certificate_deterministic {κ P η D D' : M.Domain}
    (s : Oc_square_d κ P η D) (t : Oc_square_d κ P η D') : D = D' := by
  have one {B C} (a : Oc_square_d κ P η B) (b : Oc_square_d κ P η C)
      {p c} (pc : Rd_entry_d p c B) : Rd_entry_d p c C := by
    have pt := (a.2.2.2.1.bound_l pc).1
    obtain ⟨i,_,j,_,ij⟩ := a.2.1.1 p pt
    have token := (a.codes_l Z i j c).mpr ⟨p,pt,ij,pc⟩
    obtain ⟨p',_,ij',pc'⟩ := (b.codes_l Z i j c).mp token
    exact kpair_unique_l M Z.1 ij' ij ▸ pc'
  exact (fn0_function_l K s.2.2.2.1).1.1.eq_of_pairMember_iff Z.1
    (fn0_function_l K t.2.2.2.1).1.1 (fun _ _ => ⟨one s t,one t s⟩)

include Z in
/-- The sum's finite-word tree is OD from the ordinal bounds and the
given OD family. Neither the decoder nor the enumeration of branches
is an extra OD parameter. -/
theorem ordinal_sum_is_od {w κ η H W P D Y F d : M.Domain}
    (hw : M.IsOmega w) (s : Oc_square_d κ P η D) (Hod : Od_d (M:=M) H)
    (target : M.IsCartesianProduct I Y w η) (fy : Fseq_space_d I w Y F)
    (rel : M.IsSetRelation I d)
    (ed : ∀ u v, Rd_entry_d u v d ↔ M.mem u Y ∧ OrdTagDecode_d P D u v)
    (nodes : ∀ p, M.mem p W ↔ M.mem p F ∧ OrdTagNodeCore_d I D d H p) :
    Od_d (M:=M) W := by
  let φ : UnarySchema 4 := ⟨closedₛ ordSumDefinition_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [w,κ,η,H].get i,fun _ => w⟩
  have read U : φ.denote ρ U ↔ OrdSumDefinition_d Z w κ η H U := by
    simp only [φ,schema_read,ordSumDefinition_sat_l Z]
    rfl
  have unique U : φ.denote ρ U ↔ U = W := by
    refine (read U).trans ⟨?_,?_⟩
    · rintro ⟨P',D',Y',F',d',s',p',f',rel',ed',nd'⟩
      have grid a : M.IsCartesianProduct I a κ κ ↔ Oc_grid_d κ a :=
        (oc_grid_read_l Z.1 (KP.exists_pair K)).symm
      obtain rfl : P' = P := Z.1.eq_of_same_members _ _ (fun p =>
        ((grid P').mpr s'.2.1 p).trans (((grid P).mpr s.2.1 p).symm))
      obtain rfl : D' = D := square_certificate_deterministic Z s' s
      obtain rfl : Y' = Y := Z.1.eq_of_same_members _ _ (fun a => (p' a).trans (target a).symm)
      obtain rfl : F' = F := Z.1.eq_of_same_members _ _ (fun a => (f' a).trans (fy a).symm)
      obtain rfl : d' = d := rel'.eq_of_pairMember_iff Z.1 rel (fun u v => (ed' u v).trans (ed u v).symm)
      exact Z.1.eq_of_same_members _ _ (fun p => (nd' p).trans (nodes p).symm)
    · rintro rfl
      exact ⟨P,D,Y,F,d,s,target,fy,rel,ed,nodes⟩
  exact (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp (ob_closed_l Z w φ ρ
    (Fin.cases (ob_ordinal_l Z w (hw.isOrdinal K)) (Fin.cases (ob_ordinal_l Z w s.1)
      (Fin.cases (ob_ordinal_l Z w s.2.2.1) (Fin.cases (ob_of_od_l Z w Hod) (fun i => i.elim0))))) unique)

include Z in
/-- An actual ordinal-indexed family, not necessarily OD, has an ordinary
ordinal tree for the union of its projections. If the family is OD the
same constructed sum tree is OD. This uses no real-to-tree uniformizer. -/
theorem ordinal_tree_from_ordinal_tree_family {w κ X F H : M.Domain}
    (hw : M.IsOmega w) (oκ : M.IsOrdinal κ)
    (source : M.IsCartesianProduct I X w κ) (fs : Fseq_space_d I w X F)
    (family : M.IsSetFunction I H)
    (index : ∀ i T, Rd_entry_d i T H → M.mem i κ)
    (trees : ∀ i T, Rd_entry_d i T H → Tree_d F T) :
    ∃ θ Y F' W, M.IsOrdinal θ ∧ M.IsCartesianProduct I Y w θ ∧
      Fseq_space_d I w Y F' ∧ Tree_d F' W ∧
      (Od_d (M:=M) H → Od_d (M:=M) W) ∧
      ∀ x, Tp_projection_d I w w Y F' W x ↔
        ∃ i T, Rd_entry_d i T H ∧ Tp_projection_d I w w X F T x := by
  obtain ⟨P,pp⟩ := ZF.exists_cartesianProduct Z I κ κ
  obtain ⟨θ,D,s⟩ := oc_square_exists_l Z oκ pp
  obtain ⟨Y,target⟩ := ZF.exists_cartesianProduct Z I w θ
  obtain ⟨F',fy⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨d,fd,ed⟩ := ordinal_tag_decoder Z s source target
  obtain ⟨W,tree,nodes,read⟩ :=
    ordinal_tagged_tree_sum Z hw s source target fs fy family index trees fd ed
  exact ⟨θ,Y,F',W,s.2.2.1,target,fy,tree,
    fun od => ordinal_sum_is_od Z hw s od target fy fd.1.1 ed nodes,read⟩

include Z in
/-- Ordinal-indexed OD covering data are enough to build the internal
weak norm graph and its stabilization law, even if there is no one
local tree covering all of the section. This is the final gluing move
after the pointwise trees have been organized; it does not assert that
the §7.8 homogeneity transformer or the needed OD family exists. -/
theorem od_norms_from_ordinal_tree_family {w κ X F H : M.Domain}
    (hw : M.IsOmega w) (oκ : M.IsOrdinal κ)
    (source : M.IsCartesianProduct I X w κ) (fs : Fseq_space_d I w X F)
    (family : M.IsSetFunction I H) (Hod : Od_d (M:=M) H)
    (index : ∀ i T, Rd_entry_d i T H → M.mem i κ)
    (trees : ∀ i T, Rd_entry_d i T H → Tree_d F T) :
    ∃ η U G, M.IsOrdinal η ∧ M.IsSetRelation I G ∧ Od_d (M:=M) G ∧
      (∀ x, M.mem x U ↔ ∃ i T, Rd_entry_d i T H ∧ Tp_projection_d I w w X F T x) ∧
      (∀ x, M.mem x U ↔ ∃ h, Rd_entry_d x h G) ∧
      (∀ x h, Rd_entry_d x h G → Fn0_d w w x ∧ Fn0_d w η h) ∧
      ScaleCoordinateLimit w η U G := by
  obtain ⟨θ,Y,F',W,ord,pair,space,_,od,read⟩ :=
    ordinal_tree_from_ordinal_tree_family Z hw oκ source fs family index trees
  obtain ⟨U,G,rel,god,readU,dom,typed,limit⟩ :=
    od_leftmost_norms_for_ordinal_tree Z hw ord pair space (od Hod)
  exact ⟨θ,U,G,ord,rel,god,fun x => (readU x).trans (read x),dom,typed,limit⟩

#print axioms ordinal_tree_from_ordinal_tree_family
#print axioms ordinal_tagged_tree_sum
#print axioms ordinal_sum_is_od
#print axioms od_norms_from_ordinal_tree_family
end UltimateL.Intro.WeakCollapse
