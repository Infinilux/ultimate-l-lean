import ColumnZhuConcreteSignedTrees
import ColumnZhuBoundedProbeUnion
import ColumnZhuStableContinuationTruth

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5000000

/-- All actual data for one bounded collapse probe of the original
stable continuation. The last field is the exact bad-family
nonstationarity that the evaluated tower proof must establish. -/
structure ZhuNonstationaryProbe (φ:Formula 1 4) (hc:φ.FreeClosed) (w D lam α:M.Domain) where
  κ : M.Domain
  χ : M.Domain
  θ : M.Domain
  X : M.Domain
  c : M.Domain
  RX : M.Domain
  V : M.Domain
  Uθ : M.Domain
  a : M.Domain
  C : M.Domain
  S : M.Domain
  ακ : M.mem α κ
  κlam : M.mem κ lam
  card : M.IsUncountableCardinal I w κ
  θlam : M.mem θ lam
  src : Smem_d I c X RX
  tr : M.TransitiveSet X
  cert : Zc_model_d I w c X RX
  wx : M.mem w X
  χx : M.mem χ X
  ax : M.mem a X
  above : M.mem w χ
  reg : M.IsRegularCardinal I χ
  str : M.IsStrongLimitCardinal I χ
  rankV : V_d I χ V
  sub : M.MemberSubset V X
  vX : M.mem V X
  wθ : M.mem w θ
  regθ : M.IsRegularCardinal I θ
  strθ : M.IsStrongLimitCardinal I θ
  rankθ : V_d I θ Uθ
  xθ : M.mem X Uθ
  p : (smdl_structure_l I (R:=RX) src.1.2.1).Domain
  q : (smdl_structure_l I (R:=RX) src.1.2.1).Domain
  σ : (smdl_structure_l I (R:=RX) src.1.2.1).Domain
  pV : M.mem p.val V
  qV : M.mem q.val V
  O : Cond_order_d M p.val q.val p.val
  space : Fseq_space_d I w κ p.val
  order : ∀ b e,Entry_d M b e q.val↔M.mem b p.val∧M.mem e p.val∧M.MemberSubset e b
  empty : ∀ b,¬M.mem b σ.val
  valid : ∃ b,M.mem b p.val∧b≠p.val
  fseq : Fseq_space_d I w X S
  bad : ∀ N,M.mem N C↔ZhuBadShell Z φ hc w χ V X p.val q.val σ.val a D N
  nonstat : ¬Cs_stationary_d I w X S C

/-- Produce the one actual pair for one nonstationary bounded probe,
with alphabet below the original collapse bound. -/
theorem zhu_nonstationary_probe_pair
    {φ:Formula 1 4} {hc:φ.FreeClosed} {w R D lam α:M.Domain}
    (real:Baire_d I w R) (inf:M.IsInfiniteCardinal I w lam)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    (s:ZhuNonstationaryProbe CM φ hc w D lam α) :
    ∃ κ,M.mem α κ∧M.mem κ lam∧M.IsUncountableCardinal I w κ∧
      ∃ P Q,Fseq_space_d I w κ P∧Cond_order_d M P Q P∧
        (∀ a b,Entry_d M a b Q↔M.mem a P∧M.mem b P∧M.MemberSubset b a)∧
      ∃ μ B G T S,M.mem μ lam∧M.IsOrdinal μ∧GroundPair Z w R D μ B G T S∧
        QComplements (M:=M) P Q w B G T S:=by
  obtain ⟨f,fn,good⟩:=zhu_good_hull_of_nonstationary CM hc s.src s.tr real.1 s.cert s.wx
    s.p s.q s.σ ⟨s.a,s.ax⟩ s.O s.fseq s.bad s.nonstat
  obtain ⟨μ,Y,F,T,S,μθ,om,pp,fs,pt,nt,_,_,_,_,_,signs,comp⟩:=
    zhu_concrete_signed_trees CM hc real.1 s.src s.tr s.cert s.wx s.χx s.ax
      s.above s.reg s.str s.rankV s.sub s.vX s.wθ s.regθ s.strθ s.rankθ s.xθ
      s.fseq fn s.p s.q s.σ s.pV s.qV s.O s.empty s.valid (fun x=>M.mem x D) cnt good
  exact ⟨s.κ,s.ακ,s.κlam,s.card,s.p.val,s.q.val,s.space,s.O,s.order,
    μ,Y,F,T,S,inf.1.1.transitive s.θ s.θlam μ μθ,om,⟨real,pp,fs,pt,nt,signs⟩,comp⟩

/-- Final exact tree production from the proved nonstationarity of
every needed bounded probe, keeping the fixed original payoff D. -/
theorem zhu_fixed_pair_from_nonstationary_probes
    {w R D lam:M.Domain} (real:Baire_d I w R)
    (inf:M.IsInfiniteCardinal I w lam)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    (source:∀α,M.mem α lam→Nonempty (ZhuNonstationaryProbe CM zhuStableContinuationFormula
      zhuStableContinuationFormula_closed w D lam α)) :
    ∃ Y F T S,GroundPair Z w R D lam Y F T S∧
      ∀ B Q,M.CardinalLess I B lam→Cond_order_d M B Q B→QComplements (M:=M) B Q w Y F T S:=by
  apply vp_zhu_bounded_probe_union CM real inf cnt
  intro α al
  obtain ⟨p⟩:=source α al
  exact zhu_nonstationary_probe_pair CM real inf cnt p

#print axioms zhu_nonstationary_probe_pair
#print axioms zhu_fixed_pair_from_nonstationary_probes
end UltimateL.RouteCol
