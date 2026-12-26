import ColumnZhuEvalWitness
import YesMetaZFC.SetTheory.HereditaryAlgebra

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}}
set_option maxHeartbeats 2500000

set_predicate ZhuCartesian / zhu_cartesian_m (A B D) in M satisfies zhu_cartesian_read :=
  ⟪(∀ p ∈ D, ∃ x ∈ A, ∃ y ∈ B, kpair0_sat_l(p,x,y)) ∧
    (∀ x ∈ A, ∀ y ∈ B, ∃ p ∈ D, kpair0_sat_l(p,x,y))⟫

theorem zhu_cartesian_delta {n} (A B D : Term n) : (zhu_cartesian_m A B D).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.existsMem _ (kpair0_delta_l ..))))

set_predicate ZhuPairGraph / zhu_pair_graph_m (e A B D f g F) in M satisfies zhu_pair_graph_read :=
  ⟪fn0_sat_l(e,D,F) ∧ ∀ t ∈ e, ∃ x ∈ A, ∃ y ∈ B, ∃ p ∈ D,
    rd_entry0_sat_l(t,x,f) ∧ rd_entry0_sat_l(t,y,g) ∧ kpair0_sat_l(p,x,y) ∧ rd_entry0_sat_l(t,p,F)⟫

theorem zhu_pair_graph_delta {n} (e A B D f g F : Term n) :
    (zhu_pair_graph_m e A B D f g F).IsDelta0 := by
  refine .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
  exact .conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))

set_predicate ZhuPairValue / zhu_pair_value_m (A B f g t p) in M satisfies zhu_pair_value_read :=
  ⟪∃ x ∈ A, ∃ y ∈ B, rd_entry0_sat_l(t,x,f) ∧ rd_entry0_sat_l(t,y,g) ∧ kpair0_sat_l(p,x,y)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Actual paired representative of two values on a common hit condition,
with both the product carrier and graph belonging to the same hull. -/
theorem zhu_eval_pair_graph
    {w χ H c R X d T e A B f g t x y p : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (eX : M.mem e X) (aX : M.mem A X) (bX : M.mem B X) (fX : M.mem f X) (gX : M.mem g X)
    (fn : Fn0_d e A f) (gn : Fn0_d e B g)
    (te : M.mem t e) (tx : Rd_entry_d t x f) (ty : Rd_entry_d t y g) (pair : KPair_d M p x y) :
    ∃ D F,M.mem D X∧M.mem F X∧Fn0_d e D F∧Rd_entry_d t p F := by
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I A B
  have DH := ZFC.h_product_l CM hw reg above hH (sub.subset _ aX) (sub.subset _ bX) prod
  have pd : ZhuCartesian A B D := by
    refine ⟨fun p pp=>(prod p).mp pp,?_⟩
    intro x xa y yb
    obtain ⟨p,pp⟩ := I.total x y
    exact ⟨p,(prod p).mpr ⟨x,xa,y,yb,pp⟩,pp⟩
  let ρ : Env M 2 := ⟨Fin.cases A (fun _=>B),fun _=>A⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ zhu_cartesian_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ zhu_cartesian_delta .. }
  have rd z : φ.toUnarySchema.denote ρ z ↔ ZhuCartesian A B z := by
    simp only [φ,schema_eval,zhu_cartesian_read Z.1]
    rfl
  obtain ⟨D',DX,DR⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z hH) model sub elem φ ρ
    (Fin.cases aX (fun _=>bX)) DH ((rd D).mpr pd)
  obtain ⟨dr₁,dr₂⟩ := (rd D').mp DR
  have product p : M.mem p D' ↔ ∃ x,M.mem x A∧∃ y,M.mem y B∧KPair_d M p x y := by
    constructor
    · exact dr₁ p
    · rintro ⟨x,xa,y,yb,pp⟩
      obtain ⟨q,qd,qp⟩ := dr₂ x xa y yb
      exact (kpair_unique_l M Z.1 pp qp).symm ▸ qd
  let ψ : BinarySchema 4 := {code := closedₛ zhu_pair_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest}
  let σ : Env M 4 := ⟨fun i=>[A,B,f,g].get i,fun _=>A⟩
  have read z p : ψ.denote σ z p ↔ ZhuPairValue A B f g z p := by
    simp only [ψ,schema_eval,zhu_pair_value_read Z.1]
    rfl
  obtain ⟨F,FF,choose⟩ := ZFC.uniformize_formula_l I CM ψ σ (X:=e) (Y:=D') (by
    intro z ze
    obtain ⟨x,xa,zx⟩ := fn.2.1 z ze
    obtain ⟨y,yb,zy⟩ := gn.2.1 z ze
    obtain ⟨p,pp⟩ := I.total x y
    exact ⟨p,(product p).mpr ⟨x,xa,y,yb,pp⟩,(read z p).mpr ⟨x,xa,y,yb,zx,zy,pp⟩⟩)
  have fg : ZhuPairGraph e A B D' f g F := by
    refine ⟨fn0_of_function_l (ZF.modelsKP Z) FF,?_⟩
    intro z ze
    obtain ⟨p,pD,zp⟩ := FF.2.2 z ze
    obtain ⟨x,xa,y,yb,zx,zy,pp⟩ := (read z p).mp (choose z p zp)
    exact ⟨x,xa,y,yb,p,pD,zx,zy,pp,zp⟩
  have FH := ZFC.h_relation_l CM hw reg above hH (sub.subset _ eX) (sub.subset _ DX)
    (fn0_of_function_l (ZF.modelsKP Z) FF).1
  let τ : Env M 6 := ⟨fun i=>[e,A,B,D',f,g].get i,fun _=>e⟩
  let γ : Delta0UnarySchema 6 := {
    code := closedₛ zhu_pair_graph_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ zhu_pair_graph_delta .. }
  have readF z : γ.toUnarySchema.denote τ z ↔ ZhuPairGraph e A B D' f g z := by
    simp only [γ,schema_eval,zhu_pair_graph_read Z.1]
    rfl
  obtain ⟨F',FX,FR⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z hH) model sub elem γ τ
    (Fin.cases eX (Fin.cases aX (Fin.cases bX (Fin.cases DX (Fin.cases fX (Fin.cases gX (fun i=>Fin.elim0 i)))))))
    FH ((readF F).mpr fg)
  obtain ⟨ff,rows⟩ := (readF F').mp FR
  obtain ⟨x',xa',y',yb',p',pD',tx',ty',pp,tp⟩ := rows t te
  have xx : x' = x := fn.2.2 t te x' xa' x (fn.bound_l tx).2 tx' tx
  have yy : y' = y := gn.2.2 t te y' yb' y (gn.bound_l ty).2 ty' ty
  have eq : p' = p := kpair_unique_l M Z.1 (xx ▸ yy ▸ pp) pair
  exact ⟨D',F',DX,FX,ff,eq ▸ tp⟩

#print axioms zhu_eval_pair_graph
end UltimateL.RouteCol
