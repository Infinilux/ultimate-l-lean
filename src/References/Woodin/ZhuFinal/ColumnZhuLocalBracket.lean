import ColumnZhuBoundedAccessUnion
import ColumnBoundFactorOD
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 4500000

noncomputable def zhu_local_binary_m (φ : Formula 1 2) {n} (S d q x : Term n) : Formula 1 n :=
  .existsE (.existsE (.conj (pair0_m .newest S.weaken.weaken d.weaken.weaken)
    (.conj (tc_m .newest (.bound 1)) (.conj (la_m (.bound 1) q.weaken.weaken)
      (.conj (la_m (.bound 1) x.weaken.weaken)
        (la_rel_m φ (.bound 1)
          (Fin.cases x.weaken.weaken (fun _=>q.weaken.weaken))))))))

def ZhuLocalBinary (φ : Formula 1 2) (S d q x : M.Domain) : Prop :=
  ∃ (U : M.Domain) (_seed : Seed (M:=M) S d U) (qx : La_d U q) (xx : La_d U x),
    Formula.satisfies (⟨fun i=>[⟨x,xx⟩,⟨q,qx⟩].get i,fun _=>⟨x,xx⟩⟩ :
      Env (relativeModel Z U) 2) φ

theorem zhu_local_binary_read (φ : Formula 1 2) (cl : φ.FreeClosed)
    {n} (η : Env M n) (S d q x : Term n) :
    Formula.satisfies η (zhu_local_binary_m φ S d q x)↔
      ZhuLocalBinary Z φ (S.eval η) (d.eval η) (q.eval η) (x.eval η) := by
  simp only [zhu_local_binary_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    pair0_sat_l Z.1,tc_sat_l,la_sat_l K,Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest,Term.eval_bound_one_push]
  constructor
  · rintro ⟨U,p,pp,tc,qx,xx,h⟩
    let seed : Seed (M:=M) (S.eval η) (d.eval η) U := ⟨p,pp,tc⟩
    let W := relativeModel Z U
    let ρ : Env W 2 := ⟨fun i=>[⟨x.eval η,xx⟩,⟨q.eval η,qx⟩].get i,fun _=>⟨x.eval η,xx⟩⟩
    have params : ∀ i, (Fin.cases x.weaken.weaken (fun _=>q.weaken.weaken) i : Term (n+2)).eval ((η.push U).push p) = (ρ.bound i).val := by
      intro i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
      · simp only [Fin.cases_zero,Definitional.Term.eval_weaken];rfl
      · simp only [Fin.cases_succ,Definitional.Term.eval_weaken];rfl
    have rd := (la_rel_sat_l (ZF.models_kpi_l Z) U seed.transitive φ cl
      ρ ((η.push U).push p) (.bound 1) (Fin.cases x.weaken.weaken (fun _=>q.weaken.weaken))
      rfl params).mp h
    exact ⟨U,seed,qx,xx,rd⟩
  · rintro ⟨U,seed,qx,xx,h⟩
    obtain ⟨p,pp,tc⟩ := seed
    let seed : Seed (M:=M) (S.eval η) (d.eval η) U := ⟨p,pp,tc⟩
    let W := relativeModel Z U
    let ρ : Env W 2 := ⟨fun i=>[⟨x.eval η,xx⟩,⟨q.eval η,qx⟩].get i,fun _=>⟨x.eval η,xx⟩⟩
    have params : ∀ i, (Fin.cases x.weaken.weaken (fun _=>q.weaken.weaken) i : Term (n+2)).eval ((η.push U).push p) = (ρ.bound i).val := by
      intro i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
      · simp only [Fin.cases_zero,Definitional.Term.eval_weaken];rfl
      · simp only [Fin.cases_succ,Definitional.Term.eval_weaken];rfl
    exact ⟨U,p,pp,tc,qx,xx,(la_rel_sat_l (ZF.models_kpi_l Z) U seed.transitive φ cl
      ρ ((η.push U).push p) (.bound 1) (Fin.cases x.weaken.weaken (fun _=>q.weaken.weaken))
      rfl params).mpr h⟩


set_predicate ZhuBracketAt / zhuBracketAt_m (y t) in M using Z.1,J :=
  ⟪∃q p,kpair0_sat_l(t,q,p)∧Ob_eval_d(q,p,y)⟫
noncomputable def zhuBracketForm:Formula 1 2:=zhuBracketAt_m (.bound 0) (.bound 1)
theorem zhu_bracket_closed:zhuBracketForm.FreeClosed:=zhuBracketAt_m_freeClosed _ _ rfl rfl
noncomputable def zhuLocalBr_m {n}(Q x t y:Term n):Formula 1 n :=
  zhu_local_binary_m zhuBracketForm Q x t y
theorem zhu_local_br_closed {n}(Q x t y:Term n)
    (qc:Q.freeSupport=[]) (xc:x.freeSupport=[]) (tc:t.freeSupport=[]) (yc:y.freeSupport=[]):
    (zhuLocalBr_m Q x t y).FreeClosed:=by
  unfold zhuLocalBr_m zhu_local_binary_m
  exact ⟨pair0_m_freeClosed _ _ _ rfl (by simpa using qc) (by simpa using xc),
    tc_m_freeClosed _ _ rfl rfl,la_m_freeClosed _ _ rfl (by simpa using tc),
    la_m_freeClosed _ _ rfl (by simpa using yc),
    la_rel_closed_l _ zhu_bracket_closed _ _ rfl
      (Fin.cases (by simpa using yc) (fun _=>by simpa using tc))⟩
theorem zhuLocalBr_sat_l {n}(ρ:Env M n)(Q x t y:Term n):
    Formula.satisfies ρ (zhuLocalBr_m Q x t y)↔
      ZhuLocalBinary Z zhuBracketForm (Q.eval ρ) (x.eval ρ) (t.eval ρ) (y.eval ρ):=
  zhu_local_binary_read Z zhuBracketForm zhu_bracket_closed ρ Q x t y
attribute [simp] zhu_local_br_closed
set_predicate ZhuBracketLocal / zhuBracketLocal_m (Q x q y) in M using Z.1,Z :=
  ⟪∃p t,kpair0_sat_l(p,Q,x)∧kpair0_sat_l(t,q,p)∧zhuLocalBr_sat_l(Q,x,t,y)⟫

include Z in
theorem zhu_bracket_local_exact {Q x q y U:M.Domain}
    (seed:Seed (M:=M) Q x U):
    ZhuBracketLocal Z Q x q y↔
      ∃(p v:(relativeModel Z U).Domain),
        KPair_d M p.val Q x∧v.val=y∧∃a:(relativeModel Z U).Domain,a.val=q∧
          Ob_eval_d (kp_pair_l (ZF.modelsKP (la_model_zf_l U Z seed.transitive))) a p v:=by
  let L:=relativeModel Z U
  let ZL:=la_model_zf_l U Z seed.transitive
  let KL:=ZF.modelsKP ZL
  let JL:=kp_pair_l KL
  let e:FullMap L M:=⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  constructor
  · rintro ⟨p,t,pp,tt,V,sv,tl,yl,body⟩
    have eq:V=U:=sv.unique Z seed
    subst V
    let u:L.Domain:=⟨t,tl⟩
    let v:L.Domain:=⟨y,yl⟩
    obtain ⟨a,b,ab,ev⟩:=(zhuBracketAt_sat_l ZL (⟨fun j=>[v,u].get j,fun _=>v⟩:Env L 2) (.bound 0) (.bound 1)).mp body
    have eq:=J.injective (image_kpair_l e.map e.full ab) tt
    exact ⟨b,v,(show b.val=p from eq.2).symm ▸ pp,rfl,a,eq.1,ev⟩
  · rintro ⟨p,v,pp,rfl,a,rfl,ev⟩
    obtain ⟨t,tt⟩:=JL.total a p
    refine ⟨p.val,t.val,pp,image_kpair_l e.map e.full tt,U,seed,t.property,v.property,?_⟩
    exact (zhuBracketAt_sat_l ZL (⟨fun j=>[v,t].get j,fun _=>v⟩:Env L 2) (.bound 0) (.bound 1)).mpr ⟨a,p,tt,ev⟩

include Z in
theorem zhu_bracket_ord {Q x q y:M.Domain} (h:ZhuBracketLocal Z Q x q y):M.IsOrdinal q:=by
  obtain ⟨U,s⟩:=seed_exists Z Q x
  obtain ⟨p,v,_,_,a,rfl,ev⟩:=(zhu_bracket_local_exact Z s).mp h
  let W:=la_model_zf_l U Z s.transitive
  have ha:(relativeModel Z U).IsOrdinal a:=ev.elim (fun _ h=>od_eval_ordinal_l (kp_pair_l (ZF.modelsKP W)) W h.1)
  exact (KP.kp_ord_image_l (ZF.modelsKP W) K Subtype.val (la_inner_l Z s.transitive).inj
    (la_inner_l Z s.transitive).full).mp ha

include Z in
theorem zhu_bracket_injective {Q x q a b:M.Domain}
    (h:ZhuBracketLocal Z Q x q a) (h':ZhuBracketLocal Z Q x q b):a=b:=by
  obtain ⟨U,s⟩:=seed_exists Z Q x
  obtain ⟨p,v,pp,rfl,t,rfl,ev⟩:=(zhu_bracket_local_exact Z s).mp h
  obtain ⟨p',v',pp',rfl,t',te,ev'⟩:=(zhu_bracket_local_exact Z s).mp h'
  have pe:p'=p:=Subtype.ext (kpair_unique_l M Z.1 pp' pp)
  obtain rfl:=pe
  have te':t'=t:=Subtype.ext te
  obtain rfl:=te'
  exact congrArg Subtype.val (ob_eval_unique_l _ (la_model_zf_l U Z s.transitive) ev ev')

set_predicate ZhuLeastBracket / zhuLeastBracket_m (Q x q y) in M using Z,Z.1 :=
  ⟪ZhuBracketLocal(Q,x,q,y)∧∀r∈q,¬ZhuBracketLocal(Q,x,r,y)⟫
include Z in
theorem zhu_least_bracket_exists {w Q x y U:M.Domain}
    (hw:M.IsOmega w) (ord:∀a,M.mem a Q→M.IsOrdinal a) (xf:Fn0_d w w x)
    (seed:Seed (M:=M) Q x U) (yl:La_d U y):
    ∃q,ZhuLeastBracket Z Q x q y:=by
  let L:=relativeModel Z U
  let ZL:=la_model_zf_l U Z seed.transitive
  let KL:=ZF.modelsKP ZL
  let JL:=kp_pair_l KL
  let im:=la_inner_l Z seed.transitive
  let a:L.Domain:=⟨Q,seed.contains_left Z⟩
  let b:L.Domain:=⟨x,seed.contains_right Z⟩
  let c:L.Domain:=⟨y,yl⟩
  let w0:L.Domain:=⟨w,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive (hw.isOrdinal K)⟩
  obtain ⟨T,s⟩:=seed_exists ZL a b
  obtain ⟨p,pp⟩:=JL.total a b
  have eq:T.val=U:=(s.image Z ZL im).unique Z seed
  have all:La_d T c:=by
    have h:=la_model_all_l Z seed.transitive c
    have te:T=⟨U,la_seed_l U (ZF.models_kpi_l Z)⟩:=Subtype.ext eq
    exact te.symm ▸ h
  have so:∀i,L.mem i a→L.IsOrdinal i:=fun i ia=>
    (KP.kp_ord_image_l KL K Subtype.val im.inj im.full).mpr (ord i.val ia)
  have rf:Fn0_d w0 w0 b:=(rq_fn_image_l ZL Z Subtype.val im.inj im.full w0 w0 b).mpr xf
  have od:=relative_factor_all_ob ZL (la_omega_l U Z seed.transitive hw) so rf s pp c all
  obtain ⟨q,qe⟩:=(ob_code_l JL ZL).mp od
  have h:ZhuBracketLocal Z Q x q.val y:=(zhu_bracket_local_exact Z seed).mpr
    ⟨p,c,image_kpair_l Subtype.val im.full pp,rfl,q,rfl,qe⟩
  let φ:UnarySchema 3:=⟨closedₛ zhuBracketLocal_m (.bound 1) (.bound 2) .newest (.bound 3)⟩
  let ρ:Env M 3:=⟨fun i=>[Q,x,y].get i,fun _=>Q⟩
  have read r:φ.denote ρ r↔ZhuBracketLocal Z Q x r y:=by
    simp only [φ,ρ,schema_eval,zhuBracketLocal_sat_l Z];rfl
  obtain ⟨r,_,hr,least⟩:=ZF.ordinal_min_l Z φ ρ (zhu_bracket_ord Z h) ((read q.val).mpr h)
  exact ⟨r,(read r).mp hr,fun t tr ht=>least t tr ((read t).mpr ht)⟩

include Z in
theorem zhu_least_bracket_unique {Q x q r y:M.Domain}
    (h:ZhuLeastBracket Z Q x q y) (h':ZhuLeastBracket Z Q x r y):q=r:=by
  rcases KP.ordinal_trichotomy_l K (zhu_bracket_ord Z h.1) (zhu_bracket_ord Z h'.1) with eq|lt|gt
  · exact eq
  · exact (h'.2 q lt h.1).elim
  · exact (h.2 r gt h'.1).elim

#print axioms zhu_least_bracket_exists
#print axioms zhu_least_bracket_unique
#print axioms zhu_bracket_injective
end UltimateL.RouteCol
