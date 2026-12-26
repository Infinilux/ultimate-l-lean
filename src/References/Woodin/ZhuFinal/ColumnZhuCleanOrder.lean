import ColumnZhuLowCountDiagram

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}}
set_option maxHeartbeats 3000000

set_predicate ZhuCleanOrder / zhu_clean_order_m (Q R P) in M satisfies zhu_clean_order_read :=
  ⟪(∀ p∈P,∃ x∈Q,∃ y∈Q,kpair0_sat_l(p,x,y)) ∧
    (∀ x∈Q,∀ y∈Q,rd_entry0_sat_l(x,y,P)↔rd_entry0_sat_l(x,y,R))⟫

theorem zhu_clean_order_delta {n} (Q R P : Term n) : (zhu_clean_order_m Q R P).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include CM

/-- Clean the order of the captured stage by a genuine bounded formula.
The canonical original order in the stage packet need not have excluded
irrelevant nonpair junk. The cleaned order is in exactly the same X. -/
theorem zhu_captured_clean_order {w χ H c R X d T Q S : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (qX : M.mem Q X) (sX : M.mem S X) :
    ∃ P,M.mem P X∧ZhuCleanOrder Q S P := by
  obtain ⟨D,dr⟩ := ZF.exists_cartesianProduct Z I Q Q
  obtainₛ P,pr := ⟪p∈D | p∈S⟫
  have clean : ZhuCleanOrder Q S P := by
    refine ⟨fun p hp=>(dr p).mp ((pr p).mp hp).1,?_⟩
    intro x xQ y yQ
    constructor
    · rintro ⟨p,pp,pp'⟩
      exact ⟨p,pp,((pr p).mp pp').2⟩
    · rintro ⟨p,pp,ps⟩
      exact ⟨p,pp,(pr p).mpr ⟨(dr p).mpr ⟨x,xQ,y,yQ,pp⟩,ps⟩⟩
  have pH := ZFC.h_relation_l CM hw reg above hH (sub.subset _ qX) (sub.subset _ qX) clean.1
  let ρ : Env M 2 := ⟨fun i=>[Q,S].get i,fun _=>Q⟩
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ zhu_clean_order_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ zhu_clean_order_delta ..}
  have read p : ψ.toUnarySchema.denote ρ p↔ZhuCleanOrder Q S p := by
    simp only [ψ,schema_eval,zhu_clean_order_read Z.1]
    rfl
  obtain ⟨P',PX,pc⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z hH) model sub elem ψ ρ
    (Fin.cases qX (Fin.cases sX (fun k=>Fin.elim0 k))) pH ((read P).mpr clean)
  exact ⟨P',PX,(read P').mp pc⟩

theorem zhu_clean_gset {D Q R P K : M.Domain}
    (clean : ZhuCleanOrder Q R P) (O : Cond_order_d M Q R Q) (gen : Gset_d Q R Q D K) :
    Cond_order_d M Q P Q∧Gset_d Q P Q D K := by
  refine ⟨?_,?_⟩
  · refine ⟨fun p hp=>(clean.2 p hp p hp).mpr (O.refl p hp),?_,?_⟩
    · intro p q r hp hq hr pq qr
      exact (clean.2 p hp r hr).mpr (O.trans p q r hp hq hr ((clean.2 p hp q hq).mp pq) ((clean.2 q hq r hr).mp qr))
    · intro p hp hpq
      obtain ⟨a,ap,aP⟩ := hpq
      obtain ⟨x,xQ,y,yQ,v⟩ := clean.1 a aP
      have eq := (kpair_injective_l M v ap).2
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq ▸ yQ)).elim
  · refine ⟨gen.proper,gen.inhabited,?_,?_,?_⟩
    · intro p q hp hq pq
      exact gen.upward p q hp hq ((clean.2 p (gen.proper p hp).1 q hq).mp pq)
    · intro p q hp hq
      obtain ⟨r,rK,rp,rq⟩ := gen.directed p q hp hq
      exact ⟨r,rK,(clean.2 r (gen.proper r rK).1 p (gen.proper p hp).1).mpr rp,
        (clean.2 r (gen.proper r rK).1 q (gen.proper q hq).1).mpr rq⟩
    · intro p hp A aD dense
      apply gen.meets p hp A aD
      intro q hq
      obtain ⟨r,hr,ra⟩ := dense q ⟨hq.1,hq.2.1,(clean.2 q hq.1 p (gen.proper p hp).1).mpr hq.2.2⟩
      exact ⟨r,⟨hr.1,hr.2.1,(clean.2 r hr.1 q hq.1).mp hr.2.2⟩,ra⟩

#print axioms zhu_captured_clean_order
#print axioms zhu_clean_gset
end UltimateL.RouteCol
