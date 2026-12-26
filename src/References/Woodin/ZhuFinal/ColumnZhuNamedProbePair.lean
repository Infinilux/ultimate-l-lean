import ColumnZhuNamedProbeSign
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6000000

/-- The actual pair from a bounded nonstationary probe carries not
only old signs and forced coverage, but a genuine high-window name
for its sign on every whole-extension real. -/
theorem zhu_nonstationary_probe_named_pair
    {φ:Formula 1 4} {hc:φ.FreeClosed} {w R D lam α Vm a:M.Domain}
    (real:Baire_d I w R) (inf:M.IsInfiniteCardinal I w lam)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    (s:ZhuNonstationaryProbe CM φ hc w D lam α)
    (h:ZhuProbeHighData CM s Vm a):
    ∃ μ Y F T S,M.mem μ lam∧M.IsOrdinal μ∧GroundPair Z w R D μ Y F T S∧
      QComplements (M:=M) s.p.val s.q.val w Y F T S∧
      ∀ {G:M.Domain→Prop} (g:Generic_d M s.p.val s.q.val s.p.val G),
        let E:=extension_l M Z s.p.val s.q.val s.p.val G
        let EZ:=preserves_zf_l s.O Z g
        let J:=kp_pair_l (ZF.modelsKP EZ)
        ∀ j:M.Domain→E.Domain,(∀b,Gval_d M s.p.val s.q.val s.p.val G b (j b))→
          ∀x:E.Domain,Fn0_d (j w) (j w) x→
          (Tp_projection_d J (j w) (j w) (j Y) (j F) (j T) x→ZhuProbeNamedSign CM real.1 h G j x true)∧
          (Tp_projection_d J (j w) (j w) (j Y) (j F) (j S) x→ZhuProbeNamedSign CM real.1 h G j x false):=by
  obtain ⟨f,fn,good⟩:=zhu_good_hull_of_nonstationary CM hc s.src s.tr real.1 s.cert s.wx
    s.p s.q s.σ ⟨s.a,s.ax⟩ s.O s.fseq s.bad s.nonstat
  obtain ⟨μ,Y,F,T,S,μθ,om,pp,fs,pt,nt,_,_,_,_,_,signs,comp,receipt⟩:=
    zhu_concrete_signed_trees_with_bit CM hc real.1 s.src s.tr s.cert s.wx s.χx s.ax
      s.above s.reg s.str s.rankV s.sub s.vX s.wθ s.regθ s.strθ s.rankθ s.xθ
      s.fseq fn s.p s.q s.σ s.pV s.qV s.O s.empty s.valid (fun x=>M.mem x D) cnt good
  refine ⟨μ,Y,F,T,S,inf.1.1.transitive s.θ s.θlam μ μθ,om,⟨real,pp,fs,pt,nt,signs⟩,comp,?_⟩
  intro G g
  dsimp only
  intro j jg x xr
  obtain ⟨j0,jg0,read,_⟩:=receipt g
  have eq:j0=j:=funext fun b=>(jg0 b).unique_l s.O Z g (jg b)
  subst j0
  obtain ⟨τ,k,y,z,kg,named,zv,yv,pos,neg⟩:=read x xr
  constructor
  · intro px
    exact zhu_probe_named_sign CM real.1 s h g (E:=extension_l M Z s.p.val s.q.val s.p.val G) j x true τ named k kg yv zv (by
      simpa only [vpQuerySign,ite_true] using pos.mpr px)
  · intro nx
    exact zhu_probe_named_sign CM real.1 s h g (E:=extension_l M Z s.p.val s.q.val s.p.val G) j x false τ named k kg yv zv (by
      simpa only [vpQuerySign,Bool.false_eq_true,ite_false] using (Formula.satisfies_neg_iff ..).mpr (neg.mpr nx))

#print axioms zhu_nonstationary_probe_named_pair
end UltimateL.RouteCol
