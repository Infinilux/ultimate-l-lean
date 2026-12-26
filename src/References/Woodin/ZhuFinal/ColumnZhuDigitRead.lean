import ColumnZhuDigitTable

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3000000

set_predicate ZhuDigitSubset / zhu_digit_subset_m (a f B i j c) in M satisfies zhu_digit_subset_read :=
  ⟪(∀ s ∈ c,s ∈ a ∧ ZhuPointDigit(f,B,i,j,s)) ∧
      (∀ s ∈ a,ZhuPointDigit(f,B,i,j,s) → s ∈ c)⟫

theorem zhu_digit_subset_delta {n} (a f B i j c : Term n) : (zhu_digit_subset_m a f B i j c).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (zhu_point_digit_delta ..)))
    (.forallMem _ (.imp (zhu_point_digit_delta ..) (.mem ..)))

/-- Exact read of a real-coordinate at the evaluated point by the actual
old decision table and the true low-stage generic hits. -/
theorem zhu_captured_digit_read
    {w χ H c R X d T δ V Q a A f B D0 F t y : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (wX : M.mem w X) (vX : M.mem V X)
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (wV : M.mem w V)
    (carrier : Ct_carrier_d I w V Q) (aQ : M.mem a Q)
    (aX : M.mem a X) (AX : M.mem A X) (fX : M.mem f X) (BX : M.mem B X)
    (au : M.IsUnionOf A a) (fn : Fn0_d a B f)
    (ta : M.mem t a) (ht : Ch_hit_d a X t) (ty : Rd_entry_d t y f)
    (prod : M.IsCartesianProduct I D0 w w) (tab : ZhuDigitTable w Q a A f B D0 F)
    {i j p : M.Domain} (iw : M.mem i w) (jw : M.mem j w) (pair : KPair_d M p i j) :
    Rd_entry_d i j y ↔ ∃ b,ZhuCapturedCondition X Q b∧Rd_entry_d p b F := by
  have pD := (prod p).mpr ⟨i,iw,j,jw,pair⟩
  constructor
  · intro ij
    obtainₛ C,cr := ⟪s ∈ a | ZhuPointDigit(f,B,i,j,s)⟫
    have CS : ZhuDigitSubset a f B i j C :=
      ⟨fun s hs=>(cr s).mp hs,fun s sa sr=>(cr s).mpr ⟨sa,sr⟩⟩
    have CH := ZF.h_subsets_l I Z reg.isLimitOrdinal hH (sub.subset _ aX) C (fun s hs=>(CS.1 s hs).1)
    have iX := mh_natural_mem_l CM hw reg above hH model sub elem iw
    have jX := mh_natural_mem_l CM hw reg above hH model sub elem jw
    let ρ : Env M 5 := ⟨fun k=>[a,f,B,i,j].get k,fun _=>a⟩
    let φ : Delta0UnarySchema 5 := {
      code := closedₛ zhu_digit_subset_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
      delta0 := deltaₛ zhu_digit_subset_delta .. }
    have read z : φ.toUnarySchema.denote ρ z ↔ ZhuDigitSubset a f B i j z := by
      simp only [φ,schema_eval,zhu_digit_subset_read Z.1]
      rfl
    obtain ⟨b,bX,bb⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z hH) model sub elem φ ρ
      (Fin.cases aX (Fin.cases fX (Fin.cases BX (Fin.cases iX (Fin.cases jX (fun k=>Fin.elim0 k))))))
      CH ((read C).mpr CS)
    obtain ⟨r₁,r₂⟩ := (read b).mp bb
    have tb := r₂ t ta ⟨y,(fn.bound_l ty).2,ty,ij⟩
    obtain ⟨bQ,bu,bhit,ble⟩ := zhu_hit_subset CM hw reg above hH model sub elem wX vX lim rank wV carrier
      aQ AX bX au (fun s sb=>(r₁ s sb).1) tb ht
    have bc : ZhuDigitCondition a A f B i j b :=
      ⟨fun s sb=>(r₁ s sb).1,zhu_union_read_iff.mpr bu,fun s sb=>(r₁ s sb).2⟩
    obtain ⟨q,qF,qp⟩ := tab.2 p pD b bQ ⟨i,iw,j,jw,pair,bc⟩
    exact ⟨b,⟨bQ,bX,t,tb,bhit⟩,q,qp,qF⟩
  · rintro ⟨b,hb,⟨q,qp,qF⟩⟩
    obtain ⟨p',p'D,b',b'Q,qp',i',iw',j',jw',pi,bc⟩ := tab.1 q qF
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qp qp'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pi
    obtain ⟨ba,bu,good⟩ := bc
    obtain ⟨s,sb,sh⟩ := hb.2.2
    have eq := (zhu_hit_trace (zhu_union_read_iff.mp bu) sh).unique_l Z.1 (zhu_hit_trace au ht)
    obtain ⟨x,xB,tx,ij⟩ := good s sb
    exact (fn.2.2 t ta x xB y (fn.bound_l ty).2 (eq ▸ tx) ty) ▸ ij

#print axioms zhu_captured_digit_read
end UltimateL.RouteCol
