import ColumnZhuTowerBadSeed
import YesMetaZFC.SetTheory.Stationary.SingleTowerReals
import YesMetaZFC.Model.Forcing.Extension.Generic
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5000000

/-- The outstanding stationary correctness condition is isolated at
actual tower seeds, with the high parameter allowed to move. This
condition is NOT asserted here. -/
def ZhuTowerQueryCorrect {φ:Formula 1 4} (hc:φ.FreeClosed)
    {ω δ Vδ P R χ V X Q T σ a D:M.Domain}
    (hw:M.IsOmega ω) (rank:V_d I δ Vδ) (carrier:Ct_carrier_d I ω Vδ P)
    (order:∀ a b,Entry_d M a b R↔M.mem a P∧M.mem b P∧Ft_le_d a b) : Prop :=
    ∀ (G:M.Domain→Prop) (g:Generic_d M P R P G),
      let E:=extension_l M Z P R P G
      let N:=ft_structure_l Z order g
      let ZN:=ZFC.models_zf_l (ft_models_zfc_l CM hw rank (Ct_carrier_d.refines_l I carrier) order g)
      ∀ (i:M.Domain→E.Domain),Function.Injective i→
        (∀ a y,E.mem y (i a)↔∃ x,M.mem x a∧i x=y)→
        (∀ a,Gval_d M P R P G a (i a))→
      ∀ (π:N.Domain→E.Domain),Function.Injective π→
        (∀ a y,E.mem y (π a)↔∃ x,N.mem x a∧π x=y)→
        (∀ p,Ct_copy_d CM order g i p (π p))→
      ∀ {D₀:N.Domain},Ft_image_d Z order g D D₀→
      ∀ B w k V' Q' T' σ' a' e L:N.Domain,π B=i X→π w=i ω→π k=i χ→π V'=i V→π Q'=i Q→π T'=i T→π σ'=i σ→π a'=i a→
        ¬ ZhuBadWitness ZN φ hc B e L w Q' T' σ' a' D₀

/-- Actual stationary correctness for this one fixed query yields
a finite-arity closure function avoiding every actual bad shell.
The tower generic is constructed in the externally countable model
used for semantic completeness; internal hulls and their queries are
always the original sets and forcing names. -/
theorem zhu_good_club_countable {φ:Formula 1 4} (hc:φ.FreeClosed)
    {ω δ Vδ P R χ V X Q T σ a D:M.Domain}
    (u:Nat→M.Domain) (onto:Function.Surjective u)
    (hw:M.IsOmega ω) (woodin:Woodin_d I δ) (rank:V_d I δ Vδ)
    (carrier:Ct_carrier_d I ω Vδ P)
    (order:∀ a b,Entry_d M a b R↔M.mem a P∧M.mem b P∧Ft_le_d a b)
    (xV:M.mem X Vδ) (xt:M.TransitiveSet X)
    (params:M.mem ω X∧M.mem χ X∧M.mem V X∧M.mem Q X∧M.mem T X∧M.mem σ X∧M.mem a X)
    (correct:ZhuTowerQueryCorrect CM hc (χ:=χ) (V:=V) (X:=X) (Q:=Q) (T:=T) (σ:=σ) (a:=a) (D:=D) hw rank carrier order) :
    ∃ S f,Fseq_space_d I ω X S∧M.IsSetFunctionFromTo I f S X∧
      ∀ N,Fs_closed_d I ω f N→¬ ZhuBadShell Z φ hc ω χ V X Q T σ a D N := by
  obtain_dep ⟨C,bad⟩:=zhu_bad_family Z φ hc ω χ V X Q T σ a D
  obtain_dep ⟨S,space⟩:=ZF.fseq_space_exists_l I Z hw X
  have wd:=woodin
  obtain_dep ⟨_,_,_,_,reg,_,_,_⟩:=wd
  obtain ⟨P₀,pow⟩:=ZF.exists_powerSet Z X
  have cv:=v_subset_mem_l I rank (v_power_mem_l I rank reg.isLimitOrdinal xV pow)
    (fun Y hy=>(pow Y).mpr ((bad Y).mp hy).1)
  let O:=ct_order_l Z carrier order
  have notstat:¬ Cs_stationary_d I ω X S C:=by
    intro stat
    have un:=stat.1.union_l I Z hw
    have cP:=(carrier C).mpr ⟨⟨cv,X,S,un,stat.1⟩,stat.2⟩
    obtain_dep ⟨G,g,gc⟩:=internal_generic_l O u onto cP (fun eq=>KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ cP))
    obtain_dep ⟨i,checks,ifull,ii⟩:=check_map_l O Z g gc
    have ground v: Gval_d M P R P G v (i v):=(gval_check_map_l O Z g gc i checks v (i v)).mpr rfl
    obtain_dep ⟨π,pi,pf,copies,_⟩:=ct_reals_l CM hw woodin rank carrier order g i ii ifull ground
    obtain ⟨D₀,di⟩:=ft_image_total_l Z order g D
    obtain_dep ⟨B,w,k,V',Q',T',σ',a',e,L,be,we,ke,ve,qe,te,se,ae,wit⟩:=
      zhu_tower_bad_seed CM hc hw woodin rank carrier order xV xt un params
        (fun x hx=>(bad x).mp hx) g gc i ii ifull ground π pi pf copies di
    exact correct G g i ii ifull ground π pi pf copies di B w k V' Q' T' σ' a' e L be we ke ve qe te se ae wit
  obtain_dep ⟨f₀,fn₀,_⟩:=ZF.exists_constantFunction Z I (source:=S) params.1
  have avoiding:∃ f,M.IsSetFunctionFromTo I f S X∧∀ Y,M.mem Y C→¬ Fs_closed_d I ω f Y:=by
    apply Classical.byContradiction
    intro no
    have all f (fn:M.IsSetFunctionFromTo I f S X):∃ Y,M.mem Y C∧Fs_closed_d I ω f Y:=by
      apply Classical.byContradiction
      intro none
      exact no ⟨f,fn,fun Y yC closed=>none ⟨Y,yC,closed⟩⟩
    obtain_dep ⟨Y,yC,_⟩:=all f₀ fn₀
    exact notstat ⟨⟨space,fun Y hy=>((bad Y).mp hy).1,⟨Y,yC⟩,all⟩,fun Y hy=>((bad Y).mp hy).2.1⟩
  obtain ⟨f,fn,avoid⟩:=avoiding
  exact ⟨S,f,space,fn,fun Y closed fail=>avoid Y ((bad Y).mpr fail) closed⟩

#print axioms zhu_good_club_countable
end YesMetaZFC.SetTheory.Stationary
