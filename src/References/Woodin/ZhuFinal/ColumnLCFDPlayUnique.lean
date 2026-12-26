import ColumnLCFDSelect

namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The two-strategy play is unique. Use a least disagreement set in the
internal omega; not a host recursion over external natural numbers. -/
theorem game_play_unique {w R T σ τ x y : M.Domain}
    (real : Baire_d I w R)
    (s : M.IsSetFunctionFromTo I σ T w)
    (t : M.IsSetFunctionFromTo I τ T w)
    (xr : M.mem x R) (yr : M.mem y R)
    (xl : Gm_follows_d I true w σ x) (xr' : Gm_follows_d I false w τ x)
    (yl : Gm_follows_d I true w σ y) (yr' : Gm_follows_d I false w τ y) : x=y := by
  have xf := (real.2 x).mp xr
  have yf := (real.2 y).mp yr
  obtainₛ D,dr := ⟪n∈w | ∃a b,rd_entry0_sat_l(n,a,x)∧rd_entry0_sat_l(n,b,y)∧a≠b⟫
  have empty : ∀n,¬M.mem n D := by
    intro n nd
    obtain ⟨m,md,min⟩ := (real.1.isOrdinal K).wellOrder.least D
      (fun k kd=>((dr k).mp kd).1) ⟨n,nd⟩
    obtain ⟨mw,a,b,ma,mb,diff⟩ := (dr m).mp md
    obtain ⟨h,hf,xc,_⟩ := ds_prefix_l I Z real.1 xf mw
    obtain ⟨h',hf',yc,_⟩ := ds_prefix_l I Z real.1 yf mw
    have agree : h=h' := by
      apply (fn0_of_function_l K hf).ext_l Z.1 (fn0_of_function_l K hf')
      intro i im
      obtain ⟨u,_,iu⟩ := hf.2.2 i im
      obtain ⟨v,_,iv⟩ := hf'.2.2 i im
      have ux := ((xc.2 i u).mp iu).2
      have vy := ((yc.2 i v).mp iv).2
      have eq : u=v := Classical.byContradiction fun ne=>by
        have iw := (real.1.isOrdinal K).transitive m mw i im
        have iD := (dr i).mpr ⟨iw,u,v,ux,vy,ne⟩
        exact (min i iD).elim
          (fun e=>(real.1.isOrdinal K).wellOrder.linear.irrefl m mw (Z.1.eq_of_same_members m i e ▸ im))
          (fun mi=>(real.1.isOrdinal K).wellOrder.linear.irrefl m mw
            (((real.1.isOrdinal K).mem mw).transitive i im m mi))
      exact ⟨u,iu,eq.symm ▸ iv⟩
    subst h'
    by_cases even : Gm_even_d I w m
    · have sa := xl m mw even h xc a ma
      have sb := yl m mw even h yc b mb
      exact diff (s.1.2 h a b sa sb)
    · have ta := xr' m mw even h xc a ma
      have tb := yr' m mw even h yc b mb
      exact diff (t.1.2 h a b ta tb)
  apply (fn0_of_function_l K xf).ext_l Z.1 (fn0_of_function_l K yf)
  intro i iw
  obtain ⟨a,_,ia⟩ := xf.2.2 i iw
  obtain ⟨b,_,ib⟩ := yf.2.2 i iw
  have eq : a=b := Classical.byContradiction fun ne=>empty i ((dr i).mpr
    ⟨iw,a,b,ia,ib,ne⟩)
  exact ⟨a,ia,eq.symm ▸ ib⟩

#print axioms game_play_unique
end UltimateL.RouteCol.LCFD
