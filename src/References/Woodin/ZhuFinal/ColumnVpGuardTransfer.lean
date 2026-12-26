import ColumnVpTapeSupport
import ColumnVpLocalGuard
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem vp_guard_transfer {w C B L z E T tu td te tv q : M.Domain}
    (local' : ∀ P : M.Domain → Prop,VpSupport q P →
      ∃ s,VpLocalGuard Z w C B L z E T tu td te tv s ∧ P s) :
    VpLocalGuard Z w C B L z E T tu td te tv q := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i p ip
    obtain ⟨s,g,ip'⟩ := local' _ (vp_support_filter ip)
    exact g.1 i p ip'
  · intro i p j n m a ip ajn pa jm
    obtain ⟨s,g,ip',jm'⟩ := local' _ (vp_support_pair (vp_support_filter ip) (vp_support_real jm))
    exact g.2.1 i p j n m a ip' ajn pa jm'
  · intro i iw j jw a k p u r addr ak ip ju kr uc ne pu
    obtain ⟨s,g,ak',ip',ju',kr'⟩ := local' _ (vp_support_pair (vp_support_select ak)
      (vp_support_pair (vp_support_filter ip) (vp_support_pair (vp_support_play ju) (vp_support_filter kr))))
    exact g.2.2.1 i iw j jw a k p u r addr ak' ip' ju' kr' uc ne pu
  · intro i iw j jw a k p u r addr ak ip ju kr
    obtain ⟨s,g,ak',ip',ju',kr'⟩ := local' _ (vp_support_pair (vp_support_select ak)
      (vp_support_pair (vp_support_filter ip) (vp_support_pair (vp_support_filter ju) (vp_support_filter kr))))
    exact g.2.2.2.1 i iw j jw a k p u r addr ak' ip' ju' kr'
  · intro i iw a k p r addr ak ip kr pb
    obtain ⟨s,g,ak',ip',kr'⟩ := local' _ (vp_support_pair (vp_support_select ak)
      (vp_support_pair (vp_support_play ip) (vp_support_filter kr)))
    exact g.2.2.2.2.1 i iw a k p r addr ak' ip' kr' pb
  · intro i iw a k n r addr ak in' kr
    obtain ⟨s,g,ak',in'',kr'⟩ := local' _ (vp_support_pair (vp_support_select ak)
      (vp_support_pair (vp_support_real in') (vp_support_filter kr)))
    exact g.2.2.2.2.2 i iw a k n r addr ak' in'' kr'

include Z in
theorem vp_local_guard_mono {w C B L z E T tu td te tv q r : M.Domain}
    (sub : M.MemberSubset r q) (guard : VpLocalGuard Z w C B L z E T tu td te tv q) :
    VpLocalGuard Z w C B L z E T tu td te tv r :=
  vp_guard_transfer Z fun _P h=>⟨q,guard,vp_support_mono h sub⟩

include Z in
theorem vp_strategy_guard_mono {w F σ q r : M.Domain}
    (sub : M.MemberSubset r q) (guard : VpStrategyGuard Z w F σ q) :
    VpStrategyGuard Z w F σ r := by
  intro n nw turn s sf read total a na
  exact guard n nw turn s sf (fun i p ip=>⟨(read i p ip).1,vp_support_mono (q:=r) (r:=q) (P:=fun u=>VpTapePlay (M:=M) u i p) (vp_support_play (read i p ip).2) sub⟩)
    total a (vp_support_mono (q:=r) (r:=q) (P:=fun u=>VpTapePlay (M:=M) u n a) (vp_support_play na) sub)

include Z in
theorem vp_guard_branch {w D G C B L z E T tu td te tv q S : M.Domain}
    (hw : M.IsOmega w) (gs : Fseq_space_d J w D G) (qf : M.IsSetFunctionFromTo J q w D)
    (branch : Branch_d G S q)
    (valid : ∀ s,M.mem s S → VpLocalGuard Z w C B L z E T tu td te tv s) :
    VpLocalGuard Z w C B L z E T tu td te tv q := by
  apply vp_guard_transfer Z
  intro P h
  obtain ⟨s,st,hs⟩ := vp_support_branch Z hw gs qf branch h
  exact ⟨s,valid s st,hs⟩

include Z in
theorem vp_strategy_guard_branch {w Q D G F σ q S y play h s : M.Domain}
    (hw : M.IsOmega w) (gs : Fseq_space_d J w D G) (fs : Fseq_space_d J w Q F)
    (qf : M.IsSetFunctionFromTo J q w D) (branch : Branch_d G S q)
    (pf : M.IsSetFunctionFromTo J play w Q) (mat : VpTapeMatches (M:=M) q y play h s)
    (valid : ∀ r,M.mem r S → VpStrategyGuard Z w F σ r) :
    Gm_follows_d J true w σ play := by
  intro n nw turn t cut a na
  have tf := cut.isSetFunctionFromTo pf ((hw.isOrdinal K).transitive.memberSubset nw)
  have tF := (fs t).mpr ⟨n,nw,tf⟩
  obtain ⟨m,mn,mw⟩ := hw.1.2 n nw
  obtain ⟨r,rS,rr⟩ := (tree_branch_l J Z hw gs qf).mp branch m mw
  have preserve i p (im : M.mem i m) (ip : VpTapePlay (M:=M) q i p) :
      VpTapePlay (M:=M) r i p := by
    obtain ⟨v,b,k,x,c,d,ix,xc,cd,db⟩ := ip
    exact ⟨v,b,k,x,c,d,(rr.2 i x).mpr ⟨im,ix⟩,xc,cd,db⟩
  exact valid r rS n nw turn t tF
    (fun i p ip=>⟨(cut.2 i p).mp ip |>.1,preserve i p ((mn i).mpr (.inl ((cut.2 i p).mp ip).1))
      ((mat.playRead i p).mpr ((cut.2 i p).mp ip).2)⟩)
    (fun i in'=>by obtain ⟨p,_,ip⟩ := tf.2.2 i in'; exact ⟨p,ip⟩)
    a (preserve n a mn.predecessor_mem ((mat.playRead n a).mpr na))

#print axioms vp_local_guard_mono
#print axioms vp_guard_branch
#print axioms vp_strategy_guard_branch
end UltimateL.RouteCol
