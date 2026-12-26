import ColumnZhuBadPackTruthFormula
import ColumnCollapseDigitReflect
import ColumnZhuBadRankSource
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
/-- Exact actual source for the local BAD truth. A pointwise local
model contains the same finite certificate tree and ordinal data,
not a chosen global rank or coherent bad-branch selector. -/
theorem zhu_bad_local_truth {R S tsec d w Λ P Q C NP one full T F cr cd:M.Domain}
    (frm:ZhuLocalFrame R S tsec)(dr:M.mem d R)
    (hw:M.IsOmega w)(ol:M.IsOrdinal Λ)(np:Npair_d J w NP)
    (source:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (fs:Fseq_space_d J w C F)(tree:Tree_d F T)
    (allrank:∀y r d,ZhuGlobalCertAt Z w C F T cr cd y r d→∃a,ZhuDiagramRank Z w NP one d a)
    (badEq:∀y r s a,ZhuGlobalCertRank Z w NP one C F T cr cd y r a→ZhuGlobalCertRank Z w NP one C F T cr cd y s a→r=s)
    (badStrict:∀y r a b,ZhuGlobalCertRank Z w NP one C F T cr cd y r a→ZhuGlobalCertRank Z w NP one C F T cr cd y r b→a=b)
    (gs:Fin 10→M.Domain)
    (sections:∀i,ZhuSection R S (gs i))
    (entries:∀i,Rd_entry_d d ([w,Λ,P,Q,C,NP,one,full,T,F].get i) (gs i)):
    VpLocalTruth zhuBadPackFormula10 tsec gs d:=by
  obtain ⟨L,dt,tf,tt⟩:=zhu_local_frame_at Z frm dr
  have seed:=frm.read d L dt
  let N:=relativeModel Z L
  let W:=la_model_zf_l L Z tt
  let K₀:=ZF.modelsKP W
  let I:=kp_pair_l K₀
  let e:FullMap N M:=⟨Subtype.val,(la_inner_l Z tt).inj,(la_inner_l Z tt).full⟩
  have loc i v (dv:Rd_entry_d d v (gs i)):ZhuLocal S d v:=by
    obtain ⟨V,fn,lc⟩:=sections i
    exact lc d v dv
  have la i:La_d L ([w,Λ,P,Q,C,NP,one,full,T,F].get i):=(zhu_local_read Z seed).mp (loc i _ (entries i))
  let u:Fin 10→N.Domain:=fun i=>⟨[w,Λ,P,Q,C,NP,one,full,T,F].get i,la i⟩
  let w₀:=u 0
  let Λ₀:=u 1
  let P₀:=u 2
  let Q₀:=u 3
  let C₀:=u 4
  let NP₀:=u 5
  let one₀:=u 6
  let full₀:=u 7
  let T₀:=u 8
  let F₀:=u 9
  have hw₀:N.IsOmega w₀:=la_omega_l L Z tt hw
  have ol₀:N.IsOrdinal Λ₀:=(KP.kp_ord_image_l K₀ K e.map e.inj e.full).mpr ol
  have reflectProduct {A a b:N.Domain}(p:M.IsCartesianProduct J (e.map A) (e.map a) (e.map b)):
      N.IsCartesianProduct I A a b:=by
    obtain ⟨X,xp⟩:=ZF.exists_cartesianProduct W I a b
    have xpE:=image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full xp
    have eq:e.map X=e.map A:=Z.1.eq_of_same_members _ _ (fun x=>(xpE x).trans (p x).symm)
    exact e.inj eq▸xp
  have pp₀:N.IsCartesianProduct I P₀ w₀ Λ₀:=reflectProduct source.pairP
  have qp₀:N.IsCartesianProduct I Q₀ w₀ P₀:=reflectProduct source.pairQ
  have cp₀:N.IsCartesianProduct I C₀ w₀ Q₀:=reflectProduct source.pairC
  have np₀:Npair_d I w₀ NP₀:=vp_npair_reflect W Z e np
  obtain ⟨F₁,fs₁⟩:=ZF.fseq_space_exists_l I W hw₀ C₀
  have fs₁E:=image_fseq_l W Z e.map e.inj e.full hw₀ hw fs₁
  have Feq:e.map F₁=e.map F₀:=Z.1.eq_of_same_members _ _ (fun v=>(fs₁E v).trans (fs v).symm)
  have fs₀:Fseq_space_d I w₀ C₀ F₀:=e.inj Feq▸fs₁
  have tree₀:Tree_d F₀ T₀:=by
    refine ⟨fun s st=>e.mem.mp (tree.1 (e.map s) (e.mem.mpr st)),?_⟩
    intro s st q qf qs
    exact e.mem.mp (tree.2 (e.map s) (e.mem.mpr st) (e.map q) (e.mem.mpr qf)
      ((image_subset_iff_l e.map e.inj e.full).mpr qs))
  have pack:=zhu_bad_local_rank_pack W Z e (w:=w₀) (Λ:=Λ₀) (P:=P₀) (Q:=Q₀)
    (C:=C₀) (NP:=NP₀) (one:=one₀) (full:=full₀) (T:=T₀) (F:=F₀)
    hw₀ ol₀ pp₀ qp₀ cp₀ np₀ fs₀ tree₀ source allrank badEq badStrict
  have truth:Formula.satisfies (⟨u,fun _=>⟨L,la_seed_l L (ZF.models_kpi_l Z)⟩⟩:Env N 10) zhuBadPackFormula10:=
    (zhuBadPackFormula10_read W _).mpr pack
  exact (zhu_local_truth_read Z zhuBadPackFormula10_closed frm.read tf dt loc tt).mpr ⟨u,entries,truth⟩

#print axioms zhu_bad_local_truth
end UltimateL.RouteCol
