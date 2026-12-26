import ColumnZhuActualTailGivenProbe
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6000000

/-- Choose the same actual higher tail and the named probe at exactly
the specified born cardinal. The selected tail retains all
original finite fields and full cofinality, and all its rows strictly
exceed the actual birth cardinal. -/
theorem zhu_born_tail_probe_receipt
    {w Rold Dpoint lam m Vm HF P_low κ:M.Domain}
    (real:Baire_d I w Rold)(rd:M.mem Rold Vm)(inf:M.IsInfiniteCardinal I w lam)
    (wm:M.mem w m)(lm:M.mem lam m)
    (regm:M.IsRegularCardinal I m)(strm:M.IsStrongLimitCardinal I m)(rm:V_d I m Vm)
    (hf:V_d I w HF)(lowtr:M.TransitiveSet P_low)(lowct:M.CardinalLessOrEqual I P_low w)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    (cofinal:∀α,M.mem α lam→∃δ,M.mem δ lam∧M.mem α δ∧Woodin_d I δ)
    {dn:Nonempty {x // M.mem x Vm}}{DZ:(rt_model_l Vm dn).Models ZF}
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain)
    (source:∀θ,M.mem θ lam→∃T:ZhuActualTailWindow CM (w:=w) (lam:=lam) (m:=m) (Dpoint:=Dpoint) (P_low:=P_low) dn DZ θ,
        (∀i,(T.orig.a i).val=a i)∧(∀i:Fin 9,i.val<8→(T.orig.s i).val=s i)∧
        (∀ξ,M.mem ξ lam↔∃i κ,M.mem i w∧Rd_entry_d i κ T.η∧M.mem ξ κ))
    (κl:M.mem κ lam)(cardκ:M.IsUncountableCardinal I w κ):
    ∃ θ,∃ tail:ZhuActualTailWindow CM (w:=w) (lam:=lam) (m:=m) (Dpoint:=Dpoint) (P_low:=P_low) dn DZ θ,
      (∀i,(tail.orig.a i).val=a i)∧(∀i:Fin 9,i.val<8→(tail.orig.s i).val=s i)∧
      (∀ξ,M.mem ξ lam↔∃i κ,M.mem i w∧Rd_entry_d i κ tail.η∧M.mem ξ κ)∧
      (∀i δ,Rd_entry_d i δ tail.η→M.mem κ δ)∧
      ∃ p:ZhuNonstationaryProbe CM zhuStableContinuationFormula zhuStableContinuationFormula_closed w Dpoint lam w,
        p.κ=κ∧Nonempty (ZhuProbeHighData CM p Vm (tail.orig.s 8).val):=by
  obtain ⟨χ,χl,κχ,wχ⟩:=cofinal κ κl
  obtain ⟨δ,δl,χδ,wδ⟩:=cofinal χ χl
  obtain ⟨θ,θl,δθ,wθ⟩:=cofinal δ δl
  obtain ⟨wχ0,Vχ,hwχ,wχχ,regχ,strχ,rχ,_⟩:=wχ
  obtain ⟨wδ0,Vδ,hwδ,wδδ,regδ,strδ,rδ,_⟩:=wδ
  obtain ⟨wθ0,Vθ,hwθ,wθθ,regθ,strθ,rθ,_⟩:=wθ
  obtain ⟨tail,oa,os,sup⟩:=source θ θl
  have eqχ:=hwχ.eq_l Z.1 real.1
  have eqθ:=hwθ.eq_l Z.1 real.1
  obtain ⟨p,same,high⟩:=zhu_actual_tail_probe_given CM real rd inf wm lm regm strm rm hf lowtr lowct cnt tail
    cardκ.2 κχ χδ δθ θl cardκ regδ.isCardinal (eqχ ▸ wχχ) regχ strχ
    (eqθ ▸ wθθ) regθ strθ rχ rδ rθ
  have κθ:=regθ.isCardinal.1.transitive δ δθ κ (regδ.isCardinal.1.transitive χ χδ κ κχ)
  obtain ⟨_,_,_,_,reg0,_,_,_⟩:=tail.woodin _ _ tail.first
  have κ0:=reg0.isCardinal.1.transitive θ tail.firstAbove κ κθ
  have later i d (id:Rd_entry_d i d tail.η):M.mem κ d:=by
    have iw:=tail.heights.input_mem_of_pairMember id
    have oi: M.IsOrdinal i:=(real.1.isOrdinal (ZF.modelsKP Z)).mem iw
    have oo: M.IsOrdinal tail.o:=(real.1.isOrdinal (ZF.modelsKP Z)).mem tail.ow
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oo oi with eq|lt|gt
    · subst i
      have same:=tail.heights.1.2 tail.o tail.δ0 d tail.first id
      exact same ▸ κ0
    · have dd:=tail.inc tail.o i tail.δ0 d lt tail.first id
      obtain ⟨_,_,_,_,regD,_,_,_⟩:=tail.woodin _ _ id
      exact regD.isCardinal.1.transitive tail.δ0 dd κ κ0
    · exact (tail.empty i gt).elim
  exact ⟨θ,tail,oa,os,sup,later,p,same,high⟩

#print axioms zhu_born_tail_probe_receipt
end UltimateL.RouteCol
