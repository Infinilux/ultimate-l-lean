import UltimateL_WoodinGHSteelCertifiedProjection
import UltimateL_WoodinGHNormNamedReflection
import UltimateL_WoodinGHNormActualGeneratorSeed
import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax

/-! Reflect both genuine projection signs together. The internal
negative answer is justified by a rank, not by a missing branch. The
tree is selected by a unique ordinal definition in its actual Jensen
stage, not by an arbitrary choice of its real-coded presentation. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

-- Slots in the seven-variable body: T,Q,κ,w,z,r,t.
private noncomputable def steelODTag : Formula 1 2 :=
  od_eval_m (𝒞 := kpair_convention_l) (.bound 1) .newest
private theorem steelODTag_closed : steelODTag.FreeClosed :=
  od_eval_m_freeClosed _ _ rfl rfl

private noncomputable def steelShape : Formula 1 4 :=
  .conj (omega0_m (.bound 0)) (.conj (KP.ord0_m (.bound 1))
    (.conj (sh_product_m (.bound 2) (.bound 0) (.bound 1))
      (mh_tree_m (.bound 0) (.bound 2) (.bound 3))))
private theorem steelShape_closed : steelShape.FreeClosed :=
  ⟨omega0_m_freeClosed _ rfl,KP.ord0_m_freeClosed _ rfl,
    sh_product_m_freeClosed _ _ _ rfl rfl rfl,mh_tree_m_freeClosed _ _ _ rfl rfl rfl⟩
private theorem steelShape_delta : steelShape.IsDelta0 :=
  .conj (omega0_delta_l _) (.conj (KP.ord0_delta_l _)
    (.conj (sh_product_delta_l ..) (mh_tree_delta_l ..)))

private noncomputable def steelNegative : Formula 1 7 :=
  .conj (mh_section_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
    (cg_rank0_m (.bound 0) (.bound 1) (.bound 4) (.bound 5) (.bound 6))
private theorem steelNegative_closed : steelNegative.FreeClosed :=
  ⟨mh_section_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
    cg_rank0_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩
private theorem steelNegative_delta : steelNegative.IsDelta0 :=
  .conj (mh_section_delta_l ..) (cg_rank0_delta_l ..)

private noncomputable def steelPositive : Formula 1 5 :=
  mh_branch_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
private theorem steelPositive_closed : steelPositive.FreeClosed :=
  mh_branch_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
private theorem steelPositive_delta : steelPositive.IsDelta0 :=
  mh_branch_delta_l ..

private noncomputable def steelReal : Formula 1 2 :=
  fn0_m (.bound 1) (.bound 1) .newest
private theorem steelReal_closed : steelReal.FreeClosed :=
  fn0_m_freeClosed _ _ _ rfl rfl rfl
private theorem steelReal_delta : steelReal.IsDelta0 := fn0_delta_l ..

private noncomputable def steelDichotomy : Formula 1 7 :=
  .forallE (.imp (steelReal.rename (fun i => [0,4].get i))
    (.disj (.existsE (steelPositive.rename (fun i => [5,3,2,1,0].get i)))
      (.existsE (.existsE (.existsE
        (steelNegative.rename (fun i => [7,5,4,3,2,1,0].get i)))))))

private theorem steelDichotomy_closed : steelDichotomy.FreeClosed :=
  ⟨(Definitional.Formula.freeClosed_rename ..).mpr steelReal_closed,
    (Definitional.Formula.freeClosed_rename ..).mpr steelPositive_closed,
    (Definitional.Formula.freeClosed_rename ..).mpr steelNegative_closed⟩

private noncomputable def steelTreeBody : Formula 1 7 :=
  .conj (steelODTag.rename (fun i => [0,6].get i))
    (.conj (.forallE (.imp (steelODTag.rename (fun i => [0,7].get i))
      (Formula.extensionalEq .newest (.bound 1))))
      (.conj (steelShape.rename (fun i => [3,2,1,0].get i))
        (.conj steelDichotomy (.existsE (steelPositive.rename (fun i => [4,2,1,5,0].get i))))))

private theorem steelTreeBody_closed : steelTreeBody.FreeClosed :=
  ⟨(Definitional.Formula.freeClosed_rename ..).mpr steelODTag_closed,
    ⟨(Definitional.Formula.freeClosed_rename ..).mpr steelODTag_closed,
      (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩,
    (Definitional.Formula.freeClosed_rename ..).mpr steelShape_closed,
    steelDichotomy_closed,(Definitional.Formula.freeClosed_rename ..).mpr steelPositive_closed⟩

noncomputable def ghSteelTaggedTreeχ : Formula 1 3 :=
  .existsE (.existsE (.existsE (.existsE steelTreeBody)))
theorem gh_steel_tagged_tree_closed : ghSteelTaggedTreeχ.FreeClosed := steelTreeBody_closed

private theorem st_env_read {D : M.Domain} (ne : Nonempty {q // M.mem q D})
    {n} (φ : Formula 1 n) (cl : φ.FreeClosed) (η : Env (rt_model_l D ne) n) :
    St_d D φ (Subtype.val ∘ η.bound) ↔ Formula.satisfies η φ := by
  constructor
  · rintro ⟨ne',η',same,h⟩
    have en : ne' = ne := Subsingleton.elim _ _
    subst ne'
    exact (Formula.closed_env_l φ cl (funext fun i => Subtype.ext (same i))).mp h
  · exact fun h => ⟨ne,η,fun _ => rfl,h⟩

/-- Deterministic tag: the same actual stage and ordinal tag select
one tree, even when distinct real diagrams name it differently. -/
def GhSteelStageTree (D t T : M.Domain) : Prop :=
  M.mem T D ∧ St_d D steelODTag (fun i => [T,t].get i) ∧
    ∀ T', M.mem T' D → St_d D steelODTag (fun i => [T',t].get i) → T'=T

theorem gh_steel_stage_tree_unique {D t T T' : M.Domain}
    (h : GhSteelStageTree (M:=M) D t T) (h' : GhSteelStageTree (M:=M) D t T') :
    T'=T := h.2.2 T' h'.1 h'.2.1

/-- Native positive/negative certificate coverage of every real. -/
def GhSteelCompleteChart (w R Q T D : M.Domain) : Prop :=
  ∀ y, M.mem y R →
    (∃ b, M.mem b D ∧ Mh_branch_d w Q T y b) ∨
    ∃ S α h, M.mem S D ∧ M.mem α D ∧ M.mem h D ∧
      Mh_section_d w Q T y S ∧ Cg_rank_d w Q S α h

include Z in
set_option maxHeartbeats 7500000 in
theorem gh_steel_tagged_tree_ambient {w R z r t Q F T κ : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (ord : M.IsOrdinal κ) (prod : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q F) (tree : Tree_d F T) (tag : Od_eval_d J t T)
    (hit : Tp_projection_d J w w Q F T z) :
    Formula.satisfies (⟨fun i => [z,r,t].get i,fun _ => w⟩ : Env M 3) ghSteelTaggedTreeχ := by
  let η : Env M 3 := ⟨fun i => [z,r,t].get i,fun _ => w⟩
  have law (y : M.Domain) (fy : Fn0_d w w y) :
      (∃ b, Mh_branch_d w Q T y b) ∨
      ∃ S α h, Mh_section_d w Q T y S ∧ Cg_rank_d w Q S α h := by
    by_cases h : Tp_projection_d J w w Q F T y
    · obtain ⟨b,bh⟩ := h
      exact .inl ⟨b,(mh_branch_iff_l Z real.1 space).mpr bh⟩
    · obtain ⟨S,sec⟩ := mh_section_exists_l Z.1 (ZF.separates_l Z) w Q T y
      obtain ⟨α,hf,rank,_⟩ := tree_rank_onto_l Z real.1 dc space
        (Mh_section_d.tree_l Z space tree sec)
        (fun b bf branch => h ⟨b,(mh_branch_iff_l Z real.1 space).mp
          ((Mh_section_d.branch_l Z real.1 space sec bf fy).mp branch)⟩)
      exact .inr ⟨S,α,hf,sec,rank⟩
  obtain ⟨b,bh⟩ := hit
  simp only [ghSteelTaggedTreeχ,steelTreeBody,steelDichotomy,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_disj_iff,Formula.satisfies_rename,steelODTag,od_eval_sat_l J Z.1,
    Formula.satisfies_extensionalEq_iff_eq Z.1,steelShape,omega0_sat_l Z.1,KP.ord0_sat_l K,
    sh_product_sat_l K,mh_tree_sat_l Z.1,steelReal,fn0_sat_l Z.1,steelPositive,
    mh_branch_sat_l Z.1,steelNegative,mh_section_sat_l Z.1,cg_rank0_sat_l K]
  exact ⟨w,κ,Q,T,tag,(fun u h => od_eval_unique_l J Z h tag),
    ⟨(omega0_iff_l P₀ real.1).mpr rfl,ord,prod,(mh_tree_iff_l Z real.1 space).mpr tree⟩,
    law,b,(mh_branch_iff_l Z real.1 space).mpr bh⟩

include Z in
set_option maxHeartbeats 10000000 in
theorem gh_steel_tagged_tree_local {w R z r t D : M.Domain}
    (real : Baire_d J w R) (tr : M.TransitiveSet D) (inc : M.MemberSubset R D)
    (zr : M.mem z R) (rr : M.mem r R) (td : M.mem t D)
    (hit : St_d D ghSteelTaggedTreeχ (fun i => [z,r,t].get i)) :
    ∃ κ Q T F, M.mem w D ∧ M.mem κ D ∧ M.mem Q D ∧ M.mem T D ∧
      M.IsOrdinal κ ∧ M.IsCartesianProduct J Q w κ ∧ Fseq_space_d J w Q F ∧ Tree_d F T ∧
      GhSteelStageTree (M:=M) D t T ∧ GhSteelCompleteChart (M:=M) w R Q T D ∧
      (∃ b, M.mem b D ∧ Mh_branch_d w Q T z b) := by
  let ne : Nonempty {a // M.mem a D} := ⟨⟨z,inc z zr⟩⟩
  let N := rt_model_l D ne
  let z' : N.Domain := ⟨z,inc z zr⟩
  let r' : N.Domain := ⟨r,inc r rr⟩
  let t' : N.Domain := ⟨t,td⟩
  let η : Env N 3 := ⟨fun i => [z',r',t'].get i,fun _ => z'⟩
  have eqη : Subtype.val ∘ η.bound = fun i : Fin 3 => [z,r,t].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have yes := (st_env_read ne ghSteelTaggedTreeχ gh_steel_tagged_tree_closed η).mp (eqη.symm ▸ hit)
  simp only [ghSteelTaggedTreeχ,steelTreeBody,steelDichotomy,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_disj_iff,Formula.satisfies_rename,
    Formula.satisfies_extensionalEq_iff_eq (rt_model_ext_l Z.1 tr ne)] at yes
  obtain ⟨w',κ,Q,T,tag,uniq,shape,all,b,btest⟩ := yes
  let e := (((η.push w').push κ).push Q).push T
  have shape' := (rt_model_delta_l tr ne steelShape_delta
    (e.reindex (fun i => [3,2,1,0].get i))).mp shape
  simp only [steelShape,Formula.satisfies_conj_iff,omega0_sat_l Z.1,KP.ord0_sat_l K,
    sh_product_sat_l K,mh_tree_sat_l Z.1] at shape'
  have shape'' : Omega0_d w'.val ∧ M.IsOrdinal κ.val ∧
      M.IsCartesianProduct J Q.val w'.val κ.val ∧ Mh_tree_d w'.val Q.val T.val := shape'
  obtain ⟨ow,ok,pq,trT⟩ := shape''
  have ww : w'.val=w := (omega0_iff_l P₀ real.1).mp ow
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l J Z real.1 Q.val
  have fT := (mh_tree_iff_l Z real.1 fs).mp (ww ▸ trT)
  have tag' : St_d D steelODTag (fun i => [T.val,t].get i) := by
    have et : Subtype.val ∘ (e.reindex (fun i => [0,6].get i)).bound = fun i : Fin 2 => [T.val,t].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
    exact et ▸ (st_env_read ne steelODTag steelODTag_closed (e.reindex (fun i => [0,6].get i))).mpr tag
  have key : GhSteelStageTree (M:=M) D t T.val := by
    refine ⟨T.property,tag',?_⟩
    intro U Ud uTag
    let u : N.Domain := ⟨U,Ud⟩
    let eu := (e.push u).reindex (fun i => [0,7].get i)
    have es : Subtype.val ∘ eu.bound = fun i : Fin 2 => [U,t].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
    exact congrArg Subtype.val (uniq u ((st_env_read ne steelODTag steelODTag_closed eu).mp (es.symm ▸ uTag)))
  have complete : GhSteelCompleteChart (M:=M) w R Q.val T.val D := by
    intro y yr
    let y' : N.Domain := ⟨y,inc y yr⟩
    have fy := fn0_of_function_l K ((real.2 y).mp yr)
    have localReal : Formula.satisfies ((e.push y').reindex (fun i => [0,4].get i)) steelReal := by
      apply (rt_model_delta_l tr ne steelReal_delta _).mpr
      simp only [steelReal,fn0_sat_l Z.1]
      change Fn0_d w'.val w'.val y
      exact ww.symm ▸ fy
    rcases all y' localReal with ⟨q,qp⟩|⟨S,α,h,rp⟩
    · have j := (rt_model_delta_l tr ne steelPositive_delta
          (((e.push y').push q).reindex (fun i => [5,3,2,1,0].get i))).mp qp
      simp only [steelPositive,mh_branch_sat_l Z.1] at j
      have j' : Mh_branch_d w'.val Q.val T.val y q.val := j
      exact .inl ⟨q.val,q.property,ww ▸ j'⟩
    · have j := (rt_model_delta_l tr ne steelNegative_delta
          (((((e.push y').push S).push α).push h).reindex (fun i => [7,5,4,3,2,1,0].get i))).mp rp
      simp only [steelNegative,Formula.satisfies_conj_iff,mh_section_sat_l Z.1,cg_rank0_sat_l K] at j
      have j' : Mh_section_d w'.val Q.val T.val y S.val ∧ Cg_rank_d w'.val Q.val S.val α.val h.val := j
      exact .inr ⟨S.val,α.val,h.val,S.property,α.property,h.property,ww ▸ j'⟩
  have j := (rt_model_delta_l tr ne steelPositive_delta
        ((e.push b).reindex (fun i => [4,2,1,5,0].get i))).mp btest
  simp only [steelPositive,mh_branch_sat_l Z.1] at j
  have j' : Mh_branch_d w'.val Q.val T.val z b.val := j
  exact ⟨κ.val,Q.val,T.val,F,ww ▸ w'.property,κ.property,Q.property,T.property,ok,ww ▸ pq,fs,fT,key,complete,
    b.val,b.property,ww ▸ j'⟩


include Z in
theorem gh_steel_branch_same_tree {w Q Q' F T y b : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w Q F) (tree : Tree_d F T)
    (hit : Mh_branch_d w Q' T y b) : Mh_branch_d w Q T y b := by
  have bf := fn0_function_l K hit.1
  have bound {i a : M.Domain} (ia : Rd_entry_d i a b) : M.mem a Q := by
    obtain ⟨n,step,nw⟩ := hw.1.2 i (bf.input_mem_of_pairMember ia)
    obtain ⟨s,st,sf,sb⟩ := hit.2.2.2 n nw
    obtain ⟨m,_,tf⟩ := (fs s).mp (tree.1 s st)
    obtain ⟨p,_,ip⟩ := sf.2.1 i step.predecessor_mem
    have ipb : Rd_entry_d i p b := by
      obtain ⟨v,pv,vs⟩ := ip
      exact ⟨v,pv,sb v vs⟩
    exact (bf.1.2 i p a ipb ia) ▸ tf.output_mem_of_pairMember ip
  have fb : M.IsSetFunctionFromTo J b w Q :=
    ⟨bf.1,bf.2.1,fun i iw => (bf.2.2 i iw).imp fun a h => ⟨bound h.2,h.2⟩⟩
  refine ⟨fn0_of_function_l K fb,hit.2.1,?_,?_⟩
  · intro i iw a aw ia
    obtain ⟨p,_,ip,s,sp,v,vs,pair⟩ := hit.2.2.1 i iw a aw ia
    exact ⟨p,bound ip,ip,s,sp,v,vs,pair⟩
  · intro n nw
    obtain ⟨s,st,sf,sb⟩ := hit.2.2.2 n nw
    obtain ⟨m,_,tf⟩ := (fs s).mp (tree.1 s st)
    have g := fn0_function_l K sf
    have g' : M.IsSetFunctionFromTo J s n Q :=
      ⟨g.1,g.2.1,fun i ii => (g.2.2 i ii).imp fun a h => ⟨tf.output_mem_of_pairMember h.2,h.2⟩⟩
    exact ⟨s,st,fn0_of_function_l K g',sb⟩

include Z in
set_option maxHeartbeats 7500000 in
theorem gh_steel_tagged_tree_ambient_iff {w R z r t Q F T κ : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (ord : M.IsOrdinal κ) (prod : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q F) (tree : Tree_d F T) (tag : Od_eval_d J t T) :
    Formula.satisfies (⟨fun i => [z,r,t].get i,fun _ => w⟩ : Env M 3) ghSteelTaggedTreeχ ↔
      Tp_projection_d J w w Q F T z := by
  refine ⟨?_,gh_steel_tagged_tree_ambient Z real dc ord prod space tree tag⟩
  intro yes
  simp only [ghSteelTaggedTreeχ,steelTreeBody,steelDichotomy,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_disj_iff,Formula.satisfies_rename,steelODTag,od_eval_sat_l J Z.1,
    Formula.satisfies_extensionalEq_iff_eq Z.1,steelShape,omega0_sat_l Z.1,KP.ord0_sat_l K,
    sh_product_sat_l K,mh_tree_sat_l Z.1,steelReal,fn0_sat_l Z.1,steelPositive,
    mh_branch_sat_l Z.1,steelNegative,mh_section_sat_l Z.1,cg_rank0_sat_l K] at yes
  obtain ⟨w',κ',Q',T',tag',_,sh,_,b,hb⟩ := yes
  have found : Od_eval_d J t T' := tag'
  have eqT : T' = T := od_eval_unique_l J Z found tag
  have ow : Omega0_d w' := sh.1
  have ww : w'=w := (omega0_iff_l P₀ real.1).mp ow
  have hh' : Mh_branch_d w' Q' T' z b := hb
  have hh : Mh_branch_d w' Q' T z b := eqT ▸ hh'
  exact ⟨b,(mh_branch_iff_l Z real.1 space).mp (gh_steel_branch_same_tree Z real.1 space tree (ww ▸ hh))⟩

include Z in
set_option maxHeartbeats 10000000 in
theorem gh_steel_tagged_tree_local_intro {w R z r t D κ Q T F : M.Domain}
    (real : Baire_d J w R) (tr : M.TransitiveSet D) (inc : M.MemberSubset R D)
    (zr : M.mem z R) (rr : M.mem r R) (td : M.mem t D) (wd : M.mem w D)
    (kd : M.mem κ D) (qd : M.mem Q D) (tD : M.mem T D)
    (ord : M.IsOrdinal κ) (prod : M.IsCartesianProduct J Q w κ) (fs : Fseq_space_d J w Q F)
    (tree : Tree_d F T) (tag : GhSteelStageTree (M:=M) D t T)
    (complete : GhSteelCompleteChart (M:=M) w R Q T D)
    (branch : ∃ b, M.mem b D ∧ Mh_branch_d w Q T z b) :
    St_d D ghSteelTaggedTreeχ (fun i => [z,r,t].get i) := by
  let ne : Nonempty {a // M.mem a D} := ⟨⟨z,inc z zr⟩⟩
  let N := rt_model_l D ne
  let z' : N.Domain := ⟨z,inc z zr⟩
  let r' : N.Domain := ⟨r,inc r rr⟩
  let t' : N.Domain := ⟨t,td⟩
  let w' : N.Domain := ⟨w,wd⟩
  let k' : N.Domain := ⟨κ,kd⟩
  let q' : N.Domain := ⟨Q,qd⟩
  let T' : N.Domain := ⟨T,tD⟩
  let η : Env N 3 := ⟨fun i => [z',r',t'].get i,fun _ => z'⟩
  have eqη : Subtype.val ∘ η.bound = fun i : Fin 3 => [z,r,t].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  apply eqη ▸ (st_env_read ne ghSteelTaggedTreeχ gh_steel_tagged_tree_closed η).mpr
  simp only [ghSteelTaggedTreeχ,steelTreeBody,steelDichotomy,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_disj_iff,Formula.satisfies_rename,
    Formula.satisfies_extensionalEq_iff_eq (rt_model_ext_l Z.1 tr ne)]
  let e := (((η.push w').push k').push q').push T'
  refine ⟨w',k',q',T',?_,?_,?_,?_,?_⟩
  · have et : Subtype.val ∘ (e.reindex (fun i => [0,6].get i)).bound = fun i : Fin 2 => [T,t].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
    exact (st_env_read ne steelODTag steelODTag_closed (e.reindex (fun i => [0,6].get i))).mp (et.symm ▸ tag.2.1)
  · intro U uTag
    let eu := (e.push U).reindex (fun i => [0,7].get i)
    have es : Subtype.val ∘ eu.bound = fun i : Fin 2 => [U.val,t].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
    exact Subtype.ext (tag.2.2 U.val U.property (es ▸ (st_env_read ne steelODTag steelODTag_closed eu).mpr uTag))
  · apply (rt_model_delta_l tr ne steelShape_delta _).mpr
    simp only [steelShape,Formula.satisfies_conj_iff,omega0_sat_l Z.1,KP.ord0_sat_l K,
      sh_product_sat_l K,mh_tree_sat_l Z.1]
    exact ⟨(omega0_iff_l P₀ real.1).mpr rfl,ord,prod,(mh_tree_iff_l Z real.1 fs).mpr tree⟩
  · intro y yreal
    have fy := (rt_model_delta_l tr ne steelReal_delta _).mp yreal
    simp only [steelReal,fn0_sat_l Z.1] at fy
    have fy' : Fn0_d w w y.val := fy
    have yr := (real.2 y.val).mpr (fn0_function_l K fy')
    rcases complete y.val yr with ⟨b,bd,bh⟩|⟨S,α,h,sd,ad,hd,neg⟩
    · refine .inl ⟨⟨b,bd⟩,?_⟩
      apply (rt_model_delta_l tr ne steelPositive_delta _).mpr
      simp only [steelPositive,mh_branch_sat_l Z.1]
      exact bh
    · refine .inr ⟨⟨S,sd⟩,⟨α,ad⟩,⟨h,hd⟩,?_⟩
      apply (rt_model_delta_l tr ne steelNegative_delta _).mpr
      simp only [steelNegative,Formula.satisfies_conj_iff,mh_section_sat_l Z.1,cg_rank0_sat_l K]
      exact neg
  · obtain ⟨b,bd,bh⟩ := branch
    refine ⟨⟨b,bd⟩,?_⟩
    apply (rt_model_delta_l tr ne steelPositive_delta _).mpr
    simp only [steelPositive,mh_branch_sat_l Z.1]
    exact bh


include Z in
/-- A literal ordinal in a real-surjected transitive carrier is below
the very same Theta. -/
private theorem steel_chart_ord_small {R θ C N a : M.Domain}
    (th : Theta J R θ) (tr : M.TransitiveSet C) (fn : M.IsSetFunctionFromTo J N R C)
    (onto : M.IsSetSurjectiveOnto J N R C) (ord : M.IsOrdinal a) (ac : M.mem a C) :
    M.mem a θ := by
  rcases KP.ordinal_trichotomy_l K ord th.1 with head|lt|gt
  · exact (gh_no_real_hit Z th (D:=N) (fun i it => onto i (tr a ac i (head.symm ▸ it))) fn.1.2).elim
  · exact lt
  · exact (gh_no_real_hit Z th (D:=N) (fun i it => onto i (tr a ac i (ord.transitive θ gt i it))) fn.1.2).elim

include Z in
set_option maxHeartbeats 10000000 in
/-- A genuine nonempty OD ordinary tree has an exact same-projection
ordinal-tagged tree in an actual real-surjected Jensen chart. Its
canonical seed is the full signed downset of the original generator.
The reflected tree and its ordinal alphabet may change; actual
projection on every real is preserved by both certified signs. -/
theorem gh_steel_reflect_complete_tree {w R A S E x f g Q F T κ I θ : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (words : Fseq_space_d J w w I) (th : Theta J R θ)
    (sub : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (gen : ∀ y, La_d S y)
    (xr : M.mem x R) (xe : M.mem x E)
    (ord : M.IsOrdinal κ) (prod : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q F) (tree : Tree_d F T) (od : Od_d T)
    (proj : ∀ y, M.mem y R → (M.mem y E ↔ Tp_projection_d J w w Q F T y)) :
    ∃ P S₀ C N β D t κ' Q' T' F' W A₀ F₀,
      (∀ Y, M.mem Y P ↔ M.MemberSubset Y R ∧ GhSignedReducible Z R I Y A) ∧ Seed (M:=M) P R S₀ ∧
      M.TransitiveSet C ∧ M.MemberSubset R C ∧
      M.IsSetFunctionFromTo J N R C ∧ M.IsSetSurjectiveOnto J N R C ∧
      M.mem S₀ C ∧ M.mem A C ∧ M.mem P C ∧
      M.mem β C ∧ M.mem β θ ∧ M.mem D C ∧ M.mem t D ∧ M.mem t C ∧ M.IsOrdinal t ∧
      M.mem W C ∧ M.mem A₀ C ∧ M.mem F₀ C ∧
      Rc_cert_d ja_op_s (ja_env_l S₀) A₀ F₀ W ∧ M.mem β A₀ ∧ Rd_entry_d β D F₀ ∧
      Ja_d S₀ β D ∧ M.mem w D ∧ M.mem κ' D ∧ M.mem κ' θ ∧ M.mem Q' D ∧ M.mem T' D ∧
      M.IsOrdinal κ' ∧ M.IsCartesianProduct J Q' w κ' ∧ Fseq_space_d J w Q' F' ∧
      Tree_d F' T' ∧ GhSteelStageTree (M:=M) D t T' ∧ GhSteelCompleteChart (M:=M) w R Q' T' D ∧
      ∀ y, M.mem y R → (M.mem y E ↔ Tp_projection_d J w w Q' F' T' y) := by
  obtain ⟨P,S₀,FS,cone,base,all,rs,ff,onto⟩ := gh_norm_actual_generator_seed Z real words sub seed gen
  obtain ⟨q,tag⟩ := (od_code_range_l J Z).mp od
  have oq := od_eval_ordinal_l J Z tag
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have pay y (yr : M.mem y R) : M.mem y E ↔
      Formula.satisfies (⟨fun i => [y,f,q].get i,fun _ => S₀⟩ : Env M 3) ghSteelTaggedTreeχ :=
    (proj y yr).trans ((gh_steel_tagged_tree_ambient_iff Z real dc ord prod space tree tag).symm.trans
      (Formula.closed_env_l ghSteelTaggedTreeχ gh_steel_tagged_tree_closed rfl))
  obtain ⟨C,N,β,D,F₀,W,A₀,b,trC,sC,incS,nf,no,βC,dC,fC,wC,aC,bC,bd,oβ,ob,cert,βα,βD,ja,reads⟩ :=
    gh_norm_real_named_reflection Z real idx all base.transitive rs ff onto fr oq
      ghSteelTaggedTreeχ gh_steel_tagged_tree_closed pay
  have rC : M.MemberSubset R C := fun y yr => incS y (base.transitive R rs y yr)
  have rD : M.MemberSubset R D := fun y yr => Relative.ja_seed_l S₀ P₀ ja.2 y (base.transitive R rs y yr)
  have trD := ja_transitive_l S₀ P₀ base.transitive ja.2
  obtain ⟨κ',Q',T',F',wd,kd,qd,tD,ok,pq,fs,tree',tag',complete,branch⟩ :=
    gh_steel_tagged_tree_local Z real trD rD xr fr bd ((reads x xr).mp xe)
  have small := steel_chart_ord_small Z th trC nf no ok (trC D dC κ' kd)
  have βsmall := steel_chart_ord_small Z th trC nf no oβ βC
  have aP : M.mem A P := (cone A).mpr ⟨sub,(gh_signed_iff_either_reduces Z real words sub).mpr
    (.inl (reduces_refl Z real))⟩
  have pS : M.mem P S₀ := by
    obtain ⟨v,vp,tc⟩ := base
    exact tc.1 v tc.2.1 P ((vp P).mpr (.inl rfl))
  have aS := base.transitive P pS A aP
  refine ⟨P,S₀,C,N,β,D,b,κ',Q',T',F',W,A₀,F₀,cone,base,trC,rC,nf,no,sC,
    incS A aS,incS P pS,βC,βsmall,dC,bd,bC,ob,wC,aC,fC,cert,βα,βD,ja,
    wd,kd,small,qd,tD,ok,pq,fs,tree',tag',complete,?_⟩
  intro y yr
  constructor
  · intro ey
    obtain ⟨κ'',Q'',T'',F'',_,_,_,_,_,_,_,_,tag'',_,branch'⟩ :=
      gh_steel_tagged_tree_local Z real trD rD yr fr bd ((reads y yr).mp ey)
    have eqT := gh_steel_stage_tree_unique tag' tag''
    obtain ⟨p,_,ph⟩ := branch'
    exact ⟨p,(mh_branch_iff_l Z real.1 fs).mp
      (gh_steel_branch_same_tree Z real.1 fs tree' (eqT ▸ ph))⟩
  · intro py
    have branch' : ∃ p, M.mem p D ∧ Mh_branch_d w Q' T' y p := by
      rcases complete y yr with pos|⟨V,α,h,_,_,_,sec,rank⟩
      · exact pos
      · exact (gh_steel_rank_excludes_projection Z real.1 fs tree' sec rank py).elim
    exact (reads y yr).mpr (gh_steel_tagged_tree_local_intro Z real trD rD yr fr bd
      wd kd qd tD ok pq fs tree' tag' complete branch')

#print axioms gh_steel_tagged_tree_local
#print axioms gh_steel_tagged_tree_local_intro
#print axioms gh_steel_reflect_complete_tree

end UltimateL.Intro.RankMarker
