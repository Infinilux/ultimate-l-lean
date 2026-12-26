import ColumnZhuCollapsedInaccessible
import YesMetaZFC.Model.Forcing.Ground.BackgroundExtension

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3800000

theorem zhu_ground_low_entry
    {w H c R X d T W0 F0 a b C a' b' C' : M.Domain}
    (hw : M.IsOmega w) (tr : M.TransitiveSet H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (hn : Nonempty {x // M.mem x X})
    (wt : M.TransitiveSet W0) (wi : Mc_iso_d X W0 F0)
    (ae : Rd_entry_d a a' F0) (be : Rd_entry_d b b' F0) (ce : Rd_entry_d C C' F0) :
    Rd_entry_d a b C ↔ Rd_entry_d a' b' C' := by
  let ρ : Env M 3 := ⟨fun i=>[a,b,C].get i,fun _=>a⟩
  let η : Env M 3 := ⟨fun i=>[a',b',C'].get i,fun _=>a'⟩
  exact ((rd_entry0_sat_l Z.1 ρ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).symm.trans
    ((zhu_ground_collapse_delta CM hw tr model sub elem wt wi (rd_entry0_m (.bound 0) (.bound 1) (.bound 2))
      (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) (rd_entry0_delta_l ..) ρ η
      (Fin.cases ae (Fin.cases be (Fin.cases ce (fun i=>Fin.elim0 i)))) hn).trans
      (rd_entry0_sat_l Z.1 η (.bound (0:Fin 3)) (.bound 1) (.bound 2))))

/-- The literal collapsed hit filter is generic over the ACTUAL entire
captured ground W0, hence over each true low rank within it. The proof
consumes the genuine same-hull Generic_d, not ambient genericity, and
transfers each dense condition test exactly. -/
theorem zhu_ground_low_generic
    {w η H c R X d T W0 F0 i : M.Domain}
    (hw : M.IsOmega w) (tr : M.TransitiveSet H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (wX : M.mem w X)
    (wt : M.TransitiveSet W0) (wi : Mc_iso_d X W0 F0)
    (s : ZhuCapturedStage CM w η X i ⟨⟨w,wX⟩⟩) :
    ∃ Q0 R0 K0,
      Rd_entry_d s.conditions Q0 F0∧Rd_entry_d s.orderSet R0 F0∧
      (∀ q,M.mem q K0↔∃ p,ZhuCapturedCondition X s.conditions p∧Rd_entry_d p q F0)∧
      Cond_order_d M Q0 R0 Q0∧Gset_d Q0 R0 Q0 W0 K0 := by
  let hn : Nonempty {x // M.mem x X} := ⟨⟨w,wX⟩⟩
  let N := rt_model_l X hn
  let Q := s.conditions
  let S := s.orderSet
  let QN : N.Domain := ⟨Q,s.condIn⟩
  let SN : N.Domain := ⟨S,s.orderIn⟩
  have xext := (selem_sigma1_sub_l I Z hw model sub elem).extensional_l Z.1 tr
  have eN : Extensional N := ⟨fun a b h=>Subtype.ext (xext a.val a.property b.val b.property
    (fun x hx=>h ⟨x,hx⟩))⟩
  obtain ⟨Q0,q0W,qe⟩ := wi.function.2.1 Q s.condIn
  obtain ⟨R0,r0W,re⟩ := wi.function.2.1 S s.orderIn
  obtainₛ K0,kr := ⟪q ∈ W0 | ∃ p ∈ X,p ∈ Q ∧ (∃ t ∈ p,ch_hit_sat_l(p,X,t)) ∧ rd_entry0_sat_l(p,q,F0)⟫
  have kread q : M.mem q K0↔∃ p,ZhuCapturedCondition X Q p∧Rd_entry_d p q F0 := by
    constructor
    · rintro h
      obtain ⟨_,p,pX,pQ,hit,pe⟩ := (kr q).mp h
      exact ⟨p,⟨pQ,pX,hit⟩,pe⟩
    · rintro ⟨p,h,pe⟩
      exact (kr q).mpr ⟨(wi.function.bound_l pe).2,p,h.2.1,h.1,h.2.2,pe⟩
  have pre q (hq : M.mem q Q0) : ∃ p,M.mem p Q∧M.mem p X∧Rd_entry_d p q F0 := by
    obtain ⟨p,pe⟩ := wi.onto q (wt Q0 q0W q hq)
    exact ⟨p,(wi.member p Q q Q0 pe qe).mpr hq,(wi.function.bound_l pe).1,pe⟩
  have entry p q p0 q0 (pe : Rd_entry_d p p0 F0) (qe' : Rd_entry_d q q0 F0) :
      Rd_entry_d p q S↔Rd_entry_d p0 q0 R0 :=
    zhu_ground_low_entry CM hw tr model sub elem hn wt wi pe qe' re
  have sen (p q : N.Domain) : Entry_d N p q SN↔Rd_entry_d p.val q.val S := by
    let ρ : Env N 3 := ⟨fun i=>[p,q,SN].get i,fun _=>p⟩
    exact ((rd_entry0_sat_l eN ρ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).symm.trans
      ((zhu_hull_delta_read CM hw tr model sub elem hn (rd_entry0_m (.bound 0) (.bound 1) (.bound 2))
        (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) (rd_entry0_delta_l ..) ρ).trans
        (rd_entry0_sat_l Z.1 (image_env_l Subtype.val ρ) (.bound (0:Fin 3)) (.bound 1) (.bound 2))))
  have oldorder := ct_order_l Z s.carrier s.order
  have neworder : Cond_order_d M Q0 R0 Q0 := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨a,aq,aX,ae⟩ := pre p hp
      exact (entry a a p p ae ae).mp (oldorder.refl a aq)
    · intro p q r hp hq hr pq qr
      obtain ⟨a,aq,ax,ae⟩:=pre p hp
      obtain ⟨b,bq,bx,be⟩:=pre q hq
      obtain ⟨c,cq,cx,ce⟩:=pre r hr
      exact (entry a c p r ae ce).mp (oldorder.trans a b c aq bq cq ((entry a b p q ae be).mpr pq)
        ((entry b c q r be ce).mpr qr))
    · intro p hp h
      obtain ⟨a,aq,ax,ae⟩:=pre p hp
      have eq := oldorder.zero a aq ((entry a Q p Q0 ae qe).mpr h)
      have eq' : a = Q := eq
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq' ▸ aq)).elim

  refine ⟨Q0,R0,K0,qe,re,kread,neworder,?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨a,ah,ae⟩:=(kread p).mp hp
    have pq := (wi.member a Q p Q0 ae qe).mp ah.1
    exact ⟨pq,fun h=>KP.mem_irrefl_d (ZF.modelsKP Z) Q0 (h ▸ pq)⟩
  · obtain ⟨p,hp⟩:=s.generic.inhabited
    obtain ⟨p0,_,pe⟩:=wi.function.2.1 p.val p.property
    exact ⟨p0,(kread p0).mpr ⟨p.val,hp,pe⟩⟩
  · intro p q hp hq pq
    obtain ⟨a,ah,ae⟩:=(kread p).mp hp
    obtain ⟨b,bq,bx,be⟩:=pre q hq
    let aN : N.Domain := ⟨a,ah.2.1⟩
    let bN : N.Domain := ⟨b,bx⟩
    exact (kread q).mpr ⟨b,s.generic.upward aN bN ah bq ((sen aN bN).mpr ((entry a b p q ae be).mpr pq)),be⟩
  · intro p q hp hq
    obtain ⟨a,ah,ae⟩:=(kread p).mp hp
    obtain ⟨b,bh,be⟩:=(kread q).mp hq
    let aN : N.Domain := ⟨a,ah.2.1⟩
    let bN : N.Domain := ⟨b,bh.2.1⟩
    obtain ⟨r,rg,ra,rb⟩ := s.generic.directed aN bN ah bh
    obtain ⟨r0,_,rr⟩ := wi.function.2.1 r.val r.property
    exact ⟨r0,(kread r0).mpr ⟨r.val,rg,rr⟩,
      (entry r.val a r0 p rr ae).mp ((sen r aN).mp ra),
      (entry r.val b r0 q rr be).mp ((sen r bN).mp rb)⟩
  · intro p hp D0 dW dense
    obtain ⟨a,ah,ae⟩:=(kread p).mp hp
    obtain ⟨D,de⟩ := wi.onto D0 dW
    let aN : N.Domain := ⟨a,ah.2.1⟩
    let DN : N.Domain := ⟨D,(wi.function.bound_l de).1⟩
    let φ : Formula 1 4 := zhu_local_dense_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    let ρ : Env M 4 := ⟨fun k=>[Q,S,D,a].get k,fun _=>a⟩
    let η : Env M 4 := ⟨fun k=>[Q0,R0,D0,p].get k,fun _=>p⟩
    let ξ : Env N 4 := ⟨fun k=>[QN,SN,DN,aN].get k,fun _=>aN⟩
    have test : ZhuLocalDense Q0 R0 D0 p := by
      intro q hq qp
      obtain ⟨r,rq,rD⟩ := dense q ⟨hq,fun h=>KP.mem_irrefl_d (ZF.modelsKP Z) Q0 (h ▸ hq),qp⟩
      exact ⟨r,rq.1,rq.2.2,rD⟩
    have rd : Formula.satisfies η φ := (zhu_local_dense_read Z.1 η ..).mpr test
    have trf := zhu_ground_collapse_delta CM hw tr model sub elem wt wi φ (by decide) (zhu_local_dense_delta ..)
      ρ η (Fin.cases qe (Fin.cases re (Fin.cases de (Fin.cases ae (fun k=>Fin.elim0 k))))) hn
    have sat : Formula.satisfies ξ φ :=
      (zhu_hull_delta_read CM hw tr model sub elem hn φ (by decide) (zhu_local_dense_delta ..) ξ).mpr
        (trf.mpr rd)
    have den := (zhu_local_dense_read eN ξ ..).mp sat
    have olddense : Dense_d N QN SN QN (fun q=>N.mem q DN) aN := by
      intro q hq
      obtain ⟨r,rQ,rq,rD⟩ := den q hq.1 hq.2.2
      exact ⟨r,⟨rQ,fun eq=>by
        have hr : M.mem r.val Q := rQ
        have eq' : r.val = Q := congrArg Subtype.val eq
        exact KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq' ▸ hr),rq⟩,rD⟩
    obtain ⟨r,rg,rD⟩ := s.generic.meets aN ah DN olddense
    obtain ⟨r0,_,rr⟩ := wi.function.2.1 r.val r.property
    exact ⟨r0,(kread r0).mpr ⟨r.val,rg,rr⟩,(wi.member r.val D r0 D0 rr de).mp rD⟩

#print axioms zhu_ground_low_generic
end UltimateL.RouteCol
