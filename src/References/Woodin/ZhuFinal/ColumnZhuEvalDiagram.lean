import ColumnZhuEvalCounted

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}}
set_option maxHeartbeats 3000000

/-- Two literal flags distinguish member relation, full domain and
marked subset; all outputs are binary relations on the old naturals. -/
set_predicate ZhuDiagramBit / zhu_diagram_bit_m (w t f K p q i j) in M :=
  ⟪∃ a ∈ t,∃ b ∈ t,rd_entry0_sat_l(a,i,f) ∧ rd_entry0_sat_l(b,j,f) ∧
    ((p = w ∧ a ∈ b) ∨ (¬ p = w ∧ a = b ∧ (q = w ∨ a ∈ K)))⟫

theorem zhu_diagram_bit_delta {n} (w t f K p q i j : Term n) : (zhu_diagram_bit_m w t f K p q i j).IsDelta0 := by
  exact .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.disj (.conj (.atom ..) (.mem ..)) (.conj (.neg (.atom ..)) (.conj (.atom ..) (.disj (.atom ..) (.mem ..))))))))

set_predicate ZhuDiagramTable / zhu_diagram_table_m (w t f K p q C) in M satisfies zhu_diagram_table_read :=
  ⟪(∀ z ∈ C,∃ i ∈ w,∃ j ∈ w,kpair0_sat_l(z,i,j) ∧ ZhuDiagramBit(w,t,f,K,p,q,i,j)) ∧
    (∀ i ∈ w,∀ j ∈ w,ZhuDiagramBit(w,t,f,K,p,q,i,j) → rd_entry0_sat_l(i,j,C))⟫

theorem zhu_diagram_table_delta {n} (w t f K p q C : Term n) : (zhu_diagram_table_m w t f K p q C).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (zhu_diagram_bit_delta ..)))))
    (.forallMem _ (.forallMem _ (.imp (zhu_diagram_bit_delta ..) (rd_entry0_delta_l ..))))

theorem zhu_diagram_table_entry {w t f K p q C : M.Domain}
    (tab : ZhuDiagramTable w t f K p q C) (i j : M.Domain) :
    Rd_entry_d i j C↔M.mem i w∧M.mem j w∧ZhuDiagramBit w t f K p q i j := by
  constructor
  · rintro ⟨z,zp,zc⟩
    obtain ⟨i',iw,j',jw,zp',bit⟩ := tab.1 z zc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M zp zp'
    exact ⟨iw,jw,bit⟩
  · rintro ⟨iw,jw,bit⟩
    exact tab.2 i iw j jw bit

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem zhu_eval_diagram_table
    {w χ H E t f K p q : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H)
    (hn : Nonempty {x // M.mem x H}) (EH : M.MemberSubset E H)
    (wit : ZhuFiniteWitness E H hn)
    (wE : M.mem w E) (tE : M.mem t E) (fE : M.mem f E) (kE : M.mem K E)
    (pE : M.mem p E) (qE : M.mem q E) :
    ∃ C,M.mem C E∧ZhuDiagramTable w t f K p q C := by
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I w w
  obtainₛ C,cr := ⟪z ∈ D | ∃ i ∈ w,∃ j ∈ w,kpair0_sat_l(z,i,j) ∧ ZhuDiagramBit(w,t,f,K,p,q,i,j)⟫
  have tab : ZhuDiagramTable w t f K p q C := by
    refine ⟨fun z hz=>((cr z).mp hz).2,?_⟩
    intro i iw j jw bit
    obtain ⟨z,zp⟩ := I.total i j
    exact ⟨z,zp,(cr z).mpr ⟨(prod z).mpr ⟨i,iw,j,jw,zp⟩,i,iw,j,jw,zp,bit⟩⟩
  have CH := ZFC.h_relation_l CM hw reg above hH (EH _ wE) (EH _ wE)
    (fun z hz=>by obtain ⟨i,iw,j,jw,zp,_⟩:=tab.1 z hz;exact ⟨i,iw,j,jw,zp⟩)
  let N := rt_model_l H hn
  let wN : N.Domain := ⟨w,EH _ wE⟩
  let tN : N.Domain := ⟨t,EH _ tE⟩
  let fN : N.Domain := ⟨f,EH _ fE⟩
  let kN : N.Domain := ⟨K,EH _ kE⟩
  let pN : N.Domain := ⟨p,EH _ pE⟩
  let qN : N.Domain := ⟨q,EH _ qE⟩
  let ρ : Env N 6 := ⟨fun i=>[wN,tN,fN,kN,pN,qN].get i,fun _=>wN⟩
  let φ : UnarySchema 6 := {code := closedₛ zhu_diagram_table_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest}
  have read C : φ.denote ρ C↔ZhuDiagramTable w t f K p q C.val := by
    simp only [φ,schema_eval]
    rw [rt_model_delta_l (ZF.h_transitive_l I Z hH) hn (zhu_diagram_table_delta ..)]
    exact zhu_diagram_table_read Z.1 ..
  obtain ⟨C',CE,cc⟩ := wit 5 φ ρ
    (Fin.cases wE (Fin.cases tE (Fin.cases fE (Fin.cases kE (Fin.cases pE (Fin.cases qE (fun i=>Fin.elim0 i)))))))
    ⟨⟨C,CH⟩,(read _).mpr tab⟩
  exact ⟨C'.val,CE,(read C').mp cc⟩

/-- Genuine countable coded lower structure and marked generic, all three
binary diagrams in the evaluation set and based on one counting map.
These are precisely the inputs to the literal old digit-name receiver. -/
theorem zhu_eval_marked_diagram
    {w χ H E t K o : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H)
    (hn : Nonempty {x // M.mem x H}) (EH : M.MemberSubset E H)
    (wit : ZhuFiniteWitness E H hn)
    (wE : M.mem w E) (tE : M.mem t E) (kE : M.mem K E)
    (oE : M.mem o E) (ne : o≠w) (count : M.CardinalLessOrEqual I t w) :
    ∃ f L D C,M.mem f E∧Fn0_d t w f∧M.IsSetInjectionFromTo I f t w∧
      M.mem L E∧M.mem D E∧M.mem C E∧
      (∀ i j,Rd_entry_d i j L↔M.mem i w∧M.mem j w∧∃ a,M.mem a t∧∃ b,M.mem b t∧
        Rd_entry_d a i f∧Rd_entry_d b j f∧M.mem a b)∧
      (∀ i j,Rd_entry_d i j D↔M.mem i w∧M.mem j w∧∃ a,M.mem a t∧
        Rd_entry_d a i f∧Rd_entry_d a j f)∧
      (∀ i j,Rd_entry_d i j C↔M.mem i w∧M.mem j w∧∃ a,M.mem a t∧M.mem a K∧
        Rd_entry_d a i f∧Rd_entry_d a j f) := by
  obtain ⟨f,fE,ff,fi⟩ := zhu_eval_counted_injection CM hw reg above hH hn EH wit wE tE count
  obtain ⟨L,LE,LL⟩ := zhu_eval_diagram_table CM hw reg above hH hn EH wit wE tE fE kE wE wE
  obtain ⟨D,DE,DD⟩ := zhu_eval_diagram_table CM hw reg above hH hn EH wit wE tE fE kE oE wE
  obtain ⟨C,CE,CC⟩ := zhu_eval_diagram_table CM hw reg above hH hn EH wit wE tE fE kE oE oE
  have eq (a b : M.Domain) : (∀ z,M.mem z a↔M.mem z b) ↔ a=b :=
    ⟨Z.1.eq_of_same_members a b,fun h=>h ▸ fun _=>Iff.rfl⟩
  refine ⟨f,L,D,C,fE,ff,fi,LE,DE,CE,?_,?_,?_⟩
  · intro i j
    rw [zhu_diagram_table_entry LL]
    simp [ZhuDiagramBit,eq]
  · intro i j
    rw [zhu_diagram_table_entry DD]
    simp only [ZhuDiagramBit,eq,ne,false_and,not_false_eq_true,true_and,false_or]
    exact and_congr_right fun _ => and_congr_right fun _=>⟨fun ⟨a,aT,b,bt,ai,bj,h⟩=>⟨a,aT,ai,h.1.symm ▸ bj⟩,
      fun ⟨a,aT,ai,aj⟩=>⟨a,aT,a,aT,ai,aj,rfl,.inl (fun _=>trivial)⟩⟩
  · intro i j
    rw [zhu_diagram_table_entry CC]
    simp only [ZhuDiagramBit,eq,ne,false_and,not_false_eq_true,true_and,false_or]
    exact and_congr_right fun _ => and_congr_right fun _=>⟨fun ⟨a,aT,b,bt,ai,bj,h,ak⟩=>⟨a,aT,ak,ai,h.symm ▸ bj⟩,
      fun ⟨a,aT,ak,ai,aj⟩=>⟨a,aT,a,aT,ai,aj,rfl,ak⟩⟩

#print axioms zhu_eval_diagram_table
#print axioms zhu_eval_marked_diagram
end UltimateL.RouteCol
