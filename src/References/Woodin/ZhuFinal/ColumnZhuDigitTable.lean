import ColumnZhuHitSubset

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}}
set_option maxHeartbeats 3000000

set_predicate ZhuUnionRead / zhu_union_read_m (A a) in M :=
  ⟪(∀ z ∈ a, ∀ x ∈ z, x ∈ A) ∧ ∀ x ∈ A, ∃ z ∈ a, x ∈ z⟫

theorem zhu_union_read_iff {A a : M.Domain} : ZhuUnionRead A a↔M.IsUnionOf A a :=
  ⟨fun h x=>⟨h.2 x,fun ⟨z,za,xz⟩=>h.1 z za x xz⟩,
    fun h=>⟨fun z za x xz=>(h x).mpr ⟨z,za,xz⟩,fun x=> (h x).mp⟩⟩

theorem zhu_union_read_delta {n} (A a : Term n) : (zhu_union_read_m A a).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem ..))) (.forallMem _ (.existsMem _ (.mem ..)))

set_predicate ZhuPointDigit / zhu_point_digit_m (f B i j s) in M satisfies zhu_point_digit_read :=
  ⟪∃ x ∈ B, rd_entry0_sat_l(s,x,f) ∧ rd_entry0_sat_l(i,j,x)⟫

theorem zhu_point_digit_delta {n} (f B i j s : Term n) : (zhu_point_digit_m f B i j s).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

set_predicate ZhuDigitCondition / zhu_digit_condition_m (a A f B i j c) in M :=
  ⟪(∀ s ∈ c,s ∈ a) ∧ ZhuUnionRead(A,c) ∧ ∀ s ∈ c, ZhuPointDigit(f,B,i,j,s)⟫

theorem zhu_digit_condition_delta {n} (a A f B i j c : Term n) : (zhu_digit_condition_m a A f B i j c).IsDelta0 :=
  .conj (.forallMem _ (.mem ..)) (.conj (zhu_union_read_delta ..) (.forallMem _ (zhu_point_digit_delta ..)))

set_predicate ZhuDigitPair / zhu_digit_pair_m (w a A f B d c) in M :=
  ⟪∃ i ∈ w,∃ j ∈ w,kpair0_sat_l(d,i,j) ∧ ZhuDigitCondition(a,A,f,B,i,j,c)⟫

theorem zhu_digit_pair_delta {n} (w a A f B d c : Term n) : (zhu_digit_pair_m w a A f B d c).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (zhu_digit_condition_delta ..)))

set_predicate ZhuDigitTable / zhu_digit_table_m (w Q a A f B D0 F) in M satisfies zhu_digit_table_read :=
  ⟪(∀ p ∈ F, ∃ d ∈ D0, ∃ c ∈ Q, kpair0_sat_l(p,d,c) ∧ ZhuDigitPair(w,a,A,f,B,d,c)) ∧
    (∀ d ∈ D0,∀ c ∈ Q,ZhuDigitPair(w,a,A,f,B,d,c) → ∃ p ∈ F,kpair0_sat_l(p,d,c))⟫

theorem zhu_digit_table_delta {n} (w Q a A f B D0 F : Term n) : (zhu_digit_table_m w Q a A f B D0 F).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (zhu_digit_pair_delta ..)))))
    (.forallMem _ (.forallMem _ (.imp (zhu_digit_pair_delta ..) (.existsMem _ (kpair0_delta_l ..)))))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem zhu_digit_table_exists {w Q a A f B D0 : M.Domain}
    (_pr : M.IsCartesianProduct I D0 w w) :
    ∃ F,ZhuDigitTable w Q a A f B D0 F∧
      ∀ d c,Rd_entry_d d c F↔M.mem d D0∧M.mem c Q∧ZhuDigitPair w a A f B d c := by
  obtain ⟨D,pd⟩ := ZF.exists_cartesianProduct Z I D0 Q
  obtainₛ F,fr := ⟪p ∈ D | ∃ d ∈ D0, ∃ c ∈ Q, kpair0_sat_l(p,d,c) ∧ ZhuDigitPair(w,a,A,f,B,d,c)⟫
  have tt : ZhuDigitTable w Q a A f B D0 F := by
    refine ⟨fun p hp=>((fr p).mp hp).2,?_⟩
    intro d hd c hc dc
    obtain ⟨p,pp⟩ := I.total d c
    exact ⟨p,(fr p).mpr ⟨(pd p).mpr ⟨d,hd,c,hc,pp⟩,d,hd,c,hc,pp,dc⟩,pp⟩
  exact ⟨F,tt,fun d c=>⟨fun ⟨p,pp,pF⟩=>by
    obtain ⟨d',dd,c',cq,hp,dc⟩ := tt.1 p pF
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M pp hp
    exact ⟨dd,cq,dc⟩,fun ⟨dd,cq,dc⟩=>by
    obtain ⟨p,pf,pp⟩:=tt.2 d dd c cq dc
    exact ⟨p,pp,pf⟩⟩⟩

/-- All old natural-coordinate decisions for one evaluated representative
are collected into ONE literal old table in the very same capture X. -/
theorem zhu_captured_digit_table
    {w χ H c R X d T Q a A f B : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (wX : M.mem w X) (qX : M.mem Q X) (aX : M.mem a X) (AX : M.mem A X)
    (fX : M.mem f X) (BX : M.mem B X) :
    ∃ D0 F,M.mem D0 X∧M.mem F X∧M.IsCartesianProduct I D0 w w∧
      ZhuDigitTable w Q a A f B D0 F := by
  obtain ⟨P,pr⟩ := ZF.exists_cartesianProduct Z I w w
  have PH := ZFC.h_product_l CM hw reg above hH (sub.subset _ wX) (sub.subset _ wX) pr
  have pd : ZhuCartesian w w P := by
    refine ⟨fun p pp=>(pr p).mp pp,?_⟩
    intro x xw y yw
    obtain ⟨p,pp⟩ := I.total x y
    exact ⟨p,(pr p).mpr ⟨x,xw,y,yw,pp⟩,pp⟩
  let ρ : Env M 2 := ⟨fun _=>w,fun _=>w⟩
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ zhu_cartesian_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ zhu_cartesian_delta .. }
  have read p : ψ.toUnarySchema.denote ρ p ↔ ZhuCartesian w w p := by
    simp only [ψ,schema_eval,zhu_cartesian_read Z.1]
    rfl
  obtain ⟨D0,DX,dpr⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z hH) model sub elem ψ ρ
    (fun _=>wX) PH ((read P).mpr pd)
  have prod : M.IsCartesianProduct I D0 w w := by
    obtain ⟨r₁,r₂⟩ := (read D0).mp dpr
    intro p
    refine ⟨r₁ p,?_⟩
    rintro ⟨x,xw,y,yw,pp⟩
    obtain ⟨q,qd,qp⟩ := r₂ x xw y yw
    exact (kpair_unique_l M Z.1 qp pp) ▸ qd
  obtain ⟨F,ft,fr⟩ := zhu_digit_table_exists CM (Q:=Q) (a:=a) (A:=A) (f:=f) (B:=B) prod
  have rel : ∀ p,M.mem p F→∃ d,M.mem d D0∧∃ c,M.mem c Q∧KPair_d M p d c := by
    intro p pf
    obtain ⟨d,dd,c,cq,pp,_⟩ := ft.1 p pf
    exact ⟨d,dd,c,cq,pp⟩
  have FH := ZFC.h_relation_l CM hw reg above hH (sub.subset _ DX) (sub.subset _ qX) rel
  let ρ' : Env M 7 := ⟨fun i=>[w,Q,a,A,f,B,D0].get i,fun _=>w⟩
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ zhu_digit_table_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ zhu_digit_table_delta .. }
  have rr p : φ.toUnarySchema.denote ρ' p ↔ ZhuDigitTable w Q a A f B D0 p := by
    simp only [φ,schema_eval,zhu_digit_table_read Z.1]
    rfl
  obtain ⟨F',FX,FT⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z hH) model sub elem φ ρ'
    (Fin.cases wX (Fin.cases qX (Fin.cases aX (Fin.cases AX (Fin.cases fX (Fin.cases BX (Fin.cases DX (fun i=>Fin.elim0 i))))))))
    FH ((rr F).mpr ft)
  exact ⟨D0,F',DX,FX,prod,(rr F').mp FT⟩

#print axioms zhu_digit_table_exists
#print axioms zhu_captured_digit_table
end UltimateL.RouteCol
