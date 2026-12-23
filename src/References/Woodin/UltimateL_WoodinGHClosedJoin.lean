import UltimateL_WoodinGHPackedLetters

/-! Join an ordinal tree to an arbitrary closed relation on two reals.
A node records the first real and the recoded second real together
with its ordinal witness. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {ω P Q H T I F C R θ J₀ B e D G U u n s t v q : M.Domain}
  (hw : M.IsOmega ω) (pair : M.IsCartesianProduct J Q ω P)
  (space : Fseq_space_d J ω Q H) (tree : Tree_d H T)
  (inj : M.IsSetInjectionFromTo J e Q B)
  (prod : M.IsCartesianProduct J D ω B) (words : Fseq_space_d J ω D G)

def GhGuard (ω J₀ x y : M.Domain) : Prop :=
  ∀ n s t, M.mem n ω → Fn0_d n ω s → M.MemberSubset s x →
    Fn0_d n ω t → M.MemberSubset t y → Rd_entry_d s t J₀

set_predicate GhJoinNode / ghJoinNode_m (ω P Q T J₀ B e D b) in M using J :=
  ⟪∀ r, r ⊆ b → ∀ i ∈ ω, ∀ s u, Fn0_d(i,ω,s) → Fn0_d(i,B,u) → Fn0_d(i,D,r) →
    Td_zip_d(s,u,r) → ∃ t v, Fn0_d(i,ω,t) ∧ Fn0_d(i,P,v) ∧ rd_entry0_sat_l(s,t,J₀) ∧
      ∃ q ∈ T, Fn0_d(i,Q,q) ∧ Td_zip_d(t,v,q) ∧ Fseq_recode_d(e,q,u)⟫

set_predicate GhJoinTree / ghJoinTree_m (ω P Q T J₀ B e D G U) in M using Z :=
  ⟪∀ b, b ∈ U ↔ b ∈ G ∧ GhJoinNode(ω,P,Q,T,J₀,B,e,D,b)⟫

include hw in
theorem gh_join_tree (oP : Od_d P) (oQ : Od_d Q) (ot : Od_d T)
    (oj : Od_d J₀) (ob : Od_d B) (oe : Od_d e) (od : Od_d D) (og : Od_d G) :
    ∃ U, Tree_d G U ∧ Od_d U ∧ GhJoinTree Z ω P Q T J₀ B e D G U := by
  obtainₛ U,h := ⟪b ∈ G | GhJoinNode(ω,P,Q,T,J₀,B,e,D,b)⟫
  refine ⟨U,⟨fun b ub => ((h b).mp ub).1,?_⟩,?_,h⟩
  · intro b ub r rg rb
    exact (h r).mpr ⟨rg,fun u ur => ((h b).mp ub).2 u (fun d hd => rb d (ur d hd))⟩
  · let φ : UnarySchema 9 := ⟨closedₛ ghJoinTree_m
      (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) .newest⟩
    let ρ : Env M 9 := ⟨fun i => [ω,P,Q,T,J₀,B,e,D,G].get i,fun _ => ω⟩
    apply gh_od_from_parameters Z hw φ ρ (Fin.cases (od_ordinal_l Z (hw.isOrdinal K))
      (Fin.cases oP (Fin.cases oQ (Fin.cases ot (Fin.cases oj (Fin.cases ob
      (Fin.cases oe (Fin.cases od (Fin.cases og (fun j => j.elim0))))))))))
    intro Y
    have law : φ.denote ρ Y ↔ GhJoinTree Z ω P Q T J₀ B e D G Y := by
      simp only [φ,schema_eval,ghJoinTree_sat_l Z Z.1]
      rfl
    exact law.trans ⟨fun r => Z.1.eq_of_same_members _ _ fun b => (r b).trans (h b).symm,
      fun eq => eq.symm ▸ h⟩

variable (join : GhJoinTree Z ω P Q T J₀ B e D G U)

include hw pair space inj prod words join in
set_option maxHeartbeats 850000 in
theorem gh_join_projects {x : M.Domain} (xf : Fn0_d ω ω x)
    (pos : Tp_projection_d J ω ω D G U x) :
    ∃ y, Fn0_d ω ω y ∧ GhGuard (M := M) ω J₀ x y ∧ Tp_projection_d J ω ω Q H T y := by
  obtain ⟨a,b,af,bf,zip,br⟩ := (tp_zip_branch_l Z prod xf).mp pos
  have step i (iw : M.mem i ω) :
      ∃ s u t v q, Fn0_d i ω s ∧ M.MemberSubset s x ∧ Fn0_d i B u ∧ M.MemberSubset u a ∧
        Fn0_d i ω t ∧ Fn0_d i P v ∧ Rd_entry_d s t J₀ ∧ M.mem q T ∧
        Fn0_d i Q q ∧ Td_zip_d t v q ∧ Fseq_recode_d J e q u := by
    obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) iw
    obtain ⟨u,uf,uc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K af) iw
    obtain ⟨r,rf,rc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K bf) iw
    have ru := br r ((words r).mpr ⟨i,iw,rf⟩) ((ds_restrict_iff_l J rf (fn0_function_l K bf).1).mp rc)
    obtain ⟨t,v,tf,vf,st,q,h⟩ := ((join r).mp ru).2 r (fun _ h => h) i iw s u
      (fn0_of_function_l K sf) (fn0_of_function_l K uf) (fn0_of_function_l K rf)
      (zip.restrict_l Z sc uc rc)
    exact ⟨s,u,t,v,q,fn0_of_function_l K sf,(ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sc,
      fn0_of_function_l K uf,(ds_restrict_iff_l J uf (fn0_function_l K af).1).mp uc,tf,vf,st,h⟩
  obtain ⟨q,qf,code⟩ := gh_packed_limit Z hw inj af (by
    intro i iw
    obtain ⟨_,u,_,_,r,_,_,_,ua,_,_,_,_,rf,_,h⟩ := step i iw
    exact ⟨r,u,rf,h,ua⟩)
  obtain ⟨y,z,yf,zf,h⟩ := gh_unpack Z pair qf
  refine ⟨y,yf,?_,(tp_zip_branch_l Z pair yf).mpr ⟨z,q,zf,qf,h,?_⟩⟩
  · intro i s t iw sf sx tf ty
    obtain ⟨p,u,w,v,r,pf,px,_,ua,wf,vf,pw,_,rf,law,k⟩ := step i iw
    have rq := (Fseq_recode_d.subset_l J inj (fn0_function_l K rf) k code).mpr ua
    have wy := ((Td_zip_d.subset_l Z wf vf rf law h).mp rq).1
    obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mpr sx).eq Z.1
      ((ds_restrict_iff_l J (fn0_function_l K pf) (fn0_function_l K xf).1).mpr px)
    obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K yf).1).mpr ty).eq Z.1
      ((ds_restrict_iff_l J (fn0_function_l K wf) (fn0_function_l K yf).1).mpr wy)
    exact pw
  · apply (tree_branch_l J Z hw space (fn0_function_l K qf)).mpr
    intro i iw
    obtain ⟨_,_,_,_,r,_,_,_,ua,_,_,_,rt,rf,_,k⟩ := step i iw
    exact ⟨r,rt,(ds_restrict_iff_l J (fn0_function_l K rf) (fn0_function_l K qf).1).mpr
      ((Fseq_recode_d.subset_l J inj (fn0_function_l K rf) k code).mpr ua)⟩


include space tree inj prod words join in
set_option maxHeartbeats 850000 in
theorem gh_join_mem {x y l a A : M.Domain} (guard : GhGuard (M := M) ω J₀ x y)
    (car : GhCarrier (M := M) ω B D U l a A) (ax : M.MemberSubset a x)
    (nw : M.mem n ω) (nl : M.mem n l) (sf : Fn0_d n ω s) (sa : M.MemberSubset s a)
    (tf : Fn0_d n ω t) (ty : M.MemberSubset t y) (vf : Fn0_d n P v)
    (qt : M.mem q T) (qf : Fn0_d n Q q) (zip : Td_zip_d t v q)
    (code : Fseq_recode_d J e q u) : M.mem u A := by
  have uf := fn0_of_function_l K (code.function_l J Z inj.1 (fn0_function_l K qf))
  obtain ⟨b,bf,bu⟩ := td_zip_exists_l Z prod sf uf
  refine (car u).mpr ⟨n,nl,uf,s,sf,sa,b,(join b).mpr
    ⟨(words b).mpr ⟨n,nw,fn0_function_l K bf⟩,?_⟩,bf,bu⟩
  intro r rb i iw s' u' fs fu fr z
  obtain ⟨ss,uu⟩ := (Td_zip_d.subset_l Z fs fu fr z bu).mp rb
  have sub : M.MemberSubset i n := by
    intro j ji
    obtain ⟨c,_,d,dc,ds⟩ := fs.2.1 j ji
    exact (sf.bound_l ⟨d,dc,ss d ds⟩).1
  obtainₛ t',tc := ⟪t ↾ i⟫ using J
  obtainₛ v',vc := ⟪v ↾ i⟫ using J
  obtainₛ q',qc := ⟪q ↾ i⟫ using J
  have ft := tc.isSetFunctionFromTo (fn0_function_l K tf) sub
  have fv := vc.isSetFunctionFromTo (fn0_function_l K vf) sub
  have fq := qc.isSetFunctionFromTo (fn0_function_l K qf) sub
  have tt := (ds_restrict_iff_l J ft (fn0_function_l K tf).1).mp tc
  have qq := (ds_restrict_iff_l J fq (fn0_function_l K qf).1).mp qc
  have uc := (ds_restrict_iff_l J (fn0_function_l K fu) (fn0_function_l K uf).1).mpr uu
  refine ⟨t',v',fn0_of_function_l K ft,fn0_of_function_l K fv,
    guard i s' t' iw fs (fun d h => ax d (sa d (ss d h))) (fn0_of_function_l K ft)
      (fun d h => ty d (tt d h)),q',tree.2 q qt q' ((space q').mpr ⟨i,iw,fq⟩) qq,
    fn0_of_function_l K fq,zip.restrict_l Z tc vc qc,(fn0_function_l K fu).1.1,?_⟩
  intro j c
  rw [uc.2 j c,code.2 j c]
  constructor
  · rintro ⟨ji,d,jd,dc⟩
    exact ⟨d,(qc.2 j d).mpr ⟨ji,jd⟩,dc⟩
  · rintro ⟨d,jd,dc⟩
    obtain ⟨ji,jq⟩ := (qc.2 j d).mp jd
    exact ⟨ji,d,jq,dc⟩

#print axioms gh_join_tree
#print axioms gh_join_projects
#print axioms gh_join_mem
end UltimateL.Intro.RankMarker
