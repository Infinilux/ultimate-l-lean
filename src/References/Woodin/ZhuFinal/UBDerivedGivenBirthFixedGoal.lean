import UBDerivedGivenBirthReverse
import FixedMinimalShared
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteCol.AvgTree UltimateL.RouteOrdGame
variable {M W X:Structure.{0}} (ZM:M.Models ZF)(CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
local_alias "J"=>kp_pair_l (ZF.modelsKP ZM)
variable {P L: M.Domain} {G:M.Domain→Prop}
local_alias "N"=>extension_l M ZM P L P G
variable {ww lam Kp Pw Lw:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "Gw"=> (fun p=>X.mem (j.map p) f)
local_alias "Ew"=>extension_l W Z Pw Lw Pw (fun p=>X.mem (j.map p) f)
variable (eW:FullMap W Ew)
set_option maxHeartbeats 10000000

include ZM CW ZX in
theorem vp_given_birth_fixed_goal
    (countM:∃d:Nat→M.Domain,Function.Surjective d)(countW:∃d:Nat→W.Domain,Function.Surjective d)
    {w R S D U F b x0:M.Domain}
    (real:Baire_d J w R)(ad:AD_d J)(dc:Dc_d J w)
    (ordS:∀a,M.mem a S→M.IsOrdinal a)(degrees:RelDegreeSpace R S D)(martin:RelMartin R S D U)
    (space:Fseq_space_d J w D F)(ult:Maximal_d (ℳ:=M) D U)(cc:FilterZF.Cc_d w D U)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (pc:∀p,M.mem p P↔MathiasCondition ZM w F D U p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (gen:Generic_d M P L P G)(bg:G b)
    (m:FullMap M N)(ground:∀a,Gval_d M P L P G a (m.map a))
    (allOrd:∀y,N.IsOrdinal y→∃a,M.IsOrdinal a∧m.map a=y)
    {g:N.Domain}(gf:N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (preserves_zf_l O ZM gen))) g (m.map w) (m.map D))
    (fits:∀p t C,KPair_d M p t C→MathiasTree ZM w F D U t C→
      (G p↔TreeFits (M:=N) (m.map F) g (m.map t) (m.map C)))
    (xR:M.mem x0 R)
    (i:FullMap W N)(k:FullMap N X)(wk:∀a,k.map (i.map a)=j.map a)
    (high:Levy Z ww lam Kp Pw Lw)(genW:Generic_d W Pw Lw Pw Gw)
    (eg:∀a,Gval_d W Pw Lw Pw Gw a (eW.map a))
    (r:FullMap Ew X)(rg:∀a y,Gval_d W Pw Lw Pw Gw a y→r.map y=j.map a)
    (bounded:∀x,X.mem x (k.map (m.map R))↔VpNativeBoundedReal Z j ww lam f x)
    (hw:W.IsOmega ww)(inf:W.IsInfiniteCardinal I ww lam)
    (cof:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem ww κ∧
      W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ)
    {AB:X.Domain}(sub:X.MemberSubset AB (k.map (m.map R)))
    (hom:VpSymmetricHomWitness CW (w:=ww) (lam:=lam) j eW AB (k.map (m.map R)) r)
    {θ f₀ g₀:M.Domain}(th:Theta J R θ)
    (goal:GhFixedGoal (M:=X) (k.map (m.map x0)) (k.map (m.map f₀)) (k.map (m.map g₀)) AB (k.map (m.map R))):
    ∃B C α β,GhFixedGoal (M:=M) x0 f₀ g₀ B R∧M.MemberSubset B R∧GhTwoSuslin ZM w R B∧Cm_d R B C∧
      M.mem α θ∧M.mem β θ∧GhOrdinaryProjection ZM w α B∧GhOrdinaryProjection ZM w β C:=by
  obtain ⟨B,Ω,Q,FW,T,S₁,be,bsub,ord,pair⟩:=
    vp_given_birth_reverse ZM CW ZX j eW countM countW real ad dc ordS degrees martin space ult cc O bp top
      pc order gen bg m ground allOrd gf fits xR i k wk high genW eg r rg bounded hw inf cof sub hom
  have comp x (xr:M.mem x R):Tp_projection_d J w w Q FW S₁ x↔¬Tp_projection_d J w w Q FW T x:=by
    have xf:=fn0_of_function_l (ZF.modelsKP ZM) ((real.2 x).mp xr)
    exact (pair.2.2.2.2.2 x xf).2.trans (not_congr ((pair.2.2.2.2.2 x xf).1.symm))
  have read x (xr:M.mem x R):Tp_projection_d J w w Q FW T x↔X.mem (k.map (m.map x)) AB:=by
    have xf:=fn0_of_function_l (ZF.modelsKP ZM) ((real.2 x).mp xr)
    exact (pair.2.2.2.2.2 x xf).1.trans (be ▸ (m.composed k).mem.symm)
  obtain ⟨B',C,α,β,bEq,scs,cm,aθ,bθ,pa,pb⟩:=avg_signed_row_recover ZM ZX (m.composed k)
    real th ord pair.2.1 pair.2.2.1 pair.2.2.2.1 pair.2.2.2.2.1 comp sub read
  have same:B'=B:=(m.composed k).inj (bEq.trans be.symm)
  subst B'
  have good:GhFixedGoal (M:=M) x0 f₀ g₀ B R:=(fixed_truth_shared ZX ZM (m.composed k) R x0 f₀ g₀ B).mpr (be.symm ▸ goal)
  exact ⟨B,C,α,β,good,bsub,scs,cm,aθ,bθ,pa,pb⟩

#print axioms vp_given_birth_fixed_goal
end UltimateL.HODSeat.RelativeDegree.Vopenka
