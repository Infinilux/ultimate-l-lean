import ColumnZhuRankSourceActual
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N:Structure.{0}}(CM:M.Models ZFC)(CN:N.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "W" => ZFC.models_zf_l CN
local_alias "K" => ZF.modelsKP Z
local_alias "KW" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l KW
set_option maxHeartbeats 6500000
set_option maxRecDepth 5500

theorem zhu_actual_tuple_members {L:Structure.{0}}{n:Nat}{a:Fin (n+1)→L.Domain}{p U:L.Domain}
    (ut:L.TransitiveSet U)(pu:L.mem p U)(pack:Rt_tuple_d a p):∀i,L.mem (a i) U:=by
  induction n generalizing p with
  | zero=>intro i;have h:i=0:=Fin.ext (by have q:=i.isLt; simp at q; omega);subst i;exact pack.symm▸pu
  | succ n ih=>
    obtain ⟨t,pp,tr⟩:=pack
    obtain ⟨x,y,xr,yr,pr⟩:=pp
    have xu:=ut p pu x ((pr x).mpr (.inl rfl))
    have yu:=ut p pu y ((pr y).mpr (.inr rfl))
    have aU:=ut x xu (a 0) ((xr _).mpr rfl)
    have tU:=ut y yu t ((yr _).mpr (.inr rfl))
    exact Fin.cases aU (ih tU tr)

/-- An actual inaccessible window is chosen after the specific finite
ground and upper witness decks are fixed. The ordinal ranks of the
upper objects have actual checked old ordinal representatives. -/
theorem zhu_gtg_choose_window (e:FullMap M N)
    (all:∀a,N.IsOrdinal a→∃b,e.map b=a)
    (larg:∀a,M.IsOrdinal a→∃m,M.mem a m∧M.IsRegularCardinal I m∧M.IsStrongLimitCardinal I m)
    {w δ μ:M.Domain}(hw:M.IsOmega w)(od:M.IsOrdinal δ)(om:M.IsOrdinal μ)
    {n k:Nat}(a:Fin (n+1)→M.Domain)(b:Fin (k+1)→N.Domain):
    ∃m D V,M.mem w m∧M.mem δ m∧M.mem μ m∧M.IsRegularCardinal I m∧M.IsStrongLimitCardinal I m∧
      V_d I m D∧V_d J (e.map m) V∧(∀i,M.mem (a i) D)∧∀i,N.mem (b i) V:=by
  obtain ⟨p,pk⟩:=rt_tuple_exists_l K a
  obtain ⟨q,qk⟩:=rt_tuple_exists_l KW b
  obtain ⟨r,rk⟩:=ZF.rk_exists_l I Z p
  obtain ⟨s,sk⟩:=ZF.rk_exists_l J W q
  obtain ⟨t,te⟩:=all s (sk.ordinal J)
  have ot:M.IsOrdinal t:=(KP.kp_ord_image_l K KW e.map e.inj e.full).mpr (te.symm ▸ sk.ordinal J)
  have or:M.IsOrdinal r:=rk.ordinal I
  have both (x y:M.Domain)(ox:M.IsOrdinal x)(oy:M.IsOrdinal y):
      ∃m,M.mem x m∧M.mem y m∧M.IsRegularCardinal I m∧M.IsStrongLimitCardinal I m:=by
    rcases ox.trichotomy Z.1 oy (KP.difference_exists_d K) (KP.intersection_exists_d K x y) with h|h|h
    · obtain ⟨m,xm,reg,str⟩:=larg x ox
      have xy:=Z.1.eq_of_same_members x y h
      exact ⟨m,xm,xy ▸ xm,reg,str⟩
    · obtain ⟨m,ym,reg,str⟩:=larg y oy
      exact ⟨m,reg.isCardinal.1.transitive y ym x h,ym,reg,str⟩
    · obtain ⟨m,xm,reg,str⟩:=larg x ox
      exact ⟨m,xm,reg.isCardinal.1.transitive x xm y h,reg,str⟩
  obtain ⟨m0,rm,tm,reg0,_⟩:=both r t or ot
  obtain ⟨m1,m01,δm,reg1,_⟩:=both m0 δ reg0.isCardinal.1 od
  obtain ⟨m2,m12,μm,reg2,_⟩:=both m1 μ reg1.isCardinal.1 om
  obtain ⟨m,m2m,wm,reg,str⟩:=both m2 w reg2.isCardinal.1 (hw.isOrdinal K)
  have m1m:=reg.isCardinal.1.transitive m2 m2m m1 m12
  have m0m:=reg.isCardinal.1.transitive m1 m1m m0 m01
  have rm':M.mem r m:=reg.isCardinal.1.transitive m0 m0m r rm
  have tm':M.mem t m:=reg.isCardinal.1.transitive m0 m0m t tm
  have δm':M.mem δ m:=reg.isCardinal.1.transitive m1 m1m δ δm
  have μm':M.mem μ m:=reg.isCardinal.1.transitive m2 m2m μ μm
  obtain ⟨D,rank⟩:=ZF.v_exists_l I Z reg.isCardinal.1
  have mo:N.IsOrdinal (e.map m):=(KP.kp_ord_image_l K KW e.map e.inj e.full).mp reg.isCardinal.1
  obtain ⟨V,vr⟩:=ZF.v_exists_l J W mo
  have pD:M.mem p D:=(ZF.rk_mem_l I Z rk rank).mpr rm'
  have qV:N.mem q V:=(ZF.rk_mem_l J W sk vr).mpr (te ▸ e.mem.mpr tm')
  exact ⟨m,D,V,wm,δm',μm',reg,str,rank,vr,
    zhu_actual_tuple_members (v_transitive_l I rank) pD pk,
    zhu_actual_tuple_members (v_transitive_l J vr) qV qk⟩

#print axioms zhu_gtg_choose_window
end UltimateL.RouteCol
