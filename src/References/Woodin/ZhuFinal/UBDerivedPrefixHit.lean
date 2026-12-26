import UBDerivedRankImage
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M W E : Structure.{0}} (Z : M.Models ZF) (CW : W.Models ZFC) (ZE : E.Models ZF)
local_alias "ZW" => ZFC.models_zf_l CW
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "IE" => kp_pair_l KE
set_option maxHeartbeats 4000000

include Z CW ZE in
/-- Extend a prescribed finite prefix through any specified longer
condition whose exact old cut is accepted. The actual forcing
construction uses original DC in a still larger inaccessible rank
window, not DC in the Prikry extension. -/
theorem vp_prefix_hit (e : FullMap M E) (j : FullMap W E)
    {w R χ : M.Domain} {ω A A₀ n l C S P T δ V α p c : W.Domain} {H : E.Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (real' : Baire_d IE (e.map w) (e.map R))
    (hw : W.IsOmega ω) (hl : W.mem l ω) (fa : W.IsSetFunctionFromTo J A ω A₀) (nl : W.MemberSubset n l)
    (short : Fp_prefix_d ZW ω A n C S) (long : Fp_prefix_d ZW ω A l P T)
    (above : W.mem ω δ) (reg : W.IsRegularCardinal J δ) (strong : W.IsStrongLimitCardinal J δ)
    (rank : V_d J δ V) (PV : W.mem P V) (low : W.mem α δ) (sz : W.CardinalLessOrEqual J C α)
    (eq : j.map δ=e.map χ) (count : M.CardinalLessOrEqual I χ w)
    (Hsub : E.MemberSubset H (j.map C)) (small : Generic_d W C S C (fun q=>E.mem (j.map q) H))
    (pp : W.mem p P) (cut : W.IsRestrictionOf J c p n) (ch : E.mem (j.map c) H) :
    ∃ K₀,E.MemberSubset K₀ (j.map P)∧HCActual (M:=E) (e.map w) K₀∧E.mem (j.map p) K₀∧
      (∀ a,W.mem a C→(E.mem (j.map a) H↔∃ q,E.mem (j.map q) K₀∧Fp_le_d J q a))∧
      Generic_d W P T P (fun q=>E.mem (j.map q) K₀) := by
  let Hs := fun q : W.Domain=>E.mem (j.map q) H
  let B := extension_l W ZW C S C Hs
  let CB := preserves_zfc_l (short.order_l ZW) CW small
  let ZB := ZFC.models_zf_l CB
  let JB := kp_pair_l (ZF.modelsKP ZB)
  obtain ⟨b,d,D,U,J₀,V₀,F,hb,top,tail,hd,topD,pair,OP,map,graph⟩ := short.fixed_tail_l ZW long hw hl fa nl
  obtain ⟨q,t,fq,qcut,ft,tcut,joined⟩ := ((long.conditions p).mp pp).tail_split_l ZW ((short.conditions b).mp hb) nl
  have cq := cut.eq ZW.1 qcut
  subst q
  have tD := (tail.conditions t).mpr ⟨(long.conditions t).mpr ft,tcut⟩
  -- The relation is trimmed to its actual pair domain before rank transfer.
  obtain ⟨X,xr⟩ := ZF.exists_cartesianProduct ZW J D D
  obtain ⟨U',ur⟩ := KP.intersection_exists_d KW U X
  have entries a b : Entry_d W a b U'↔Entry_d W a b U := by
    constructor
    · rintro ⟨p,pair,hp⟩; exact ⟨p,pair,((ur p).mp hp).1⟩
    · rintro ⟨p,pair,hp⟩
      have ab := (tail.order a b).mp ⟨p,pair,hp⟩
      exact ⟨p,pair,(ur p).mpr ⟨hp,(xr p).mpr ⟨a,ab.1,b,ab.2.1,pair⟩⟩⟩
  have tail' : Ft_order_d ZW n b P D U' := ⟨tail.conditions,fun p q=>(entries p q).trans (tail.order p q)⟩
  have pair' : Prod_d ZW C S D U' J₀ V₀ := ⟨pair.pair,fun v w=>(pair.order v w).trans ⟨fun ⟨vJ,wJ,q,p,r,s,vp,ws,qr,ps⟩=>
    ⟨vJ,wJ,q,p,r,s,vp,ws,qr,(entries p s).mpr ps⟩,fun ⟨vJ,wJ,q,p,r,s,vp,ws,qr,ps⟩=>
    ⟨vJ,wJ,q,p,r,s,vp,ws,qr,(entries p s).mp ps⟩⟩⟩
  have DV := v_subset_mem_l J rank PV (fun q hq=>((tail.conditions q).mp hq).1)
  have UV := v_subset_mem_l J rank (ZF.v_product_mem_l J ZW rank reg.isLimitOrdinal DV DV xr) (fun p hp=>((ur p).mp hp).2)
  have bh := small.upward c b ch hb (top c (small.proper c ch).1)
  obtain ⟨k₀,checks,kfull,kinj⟩ := check_map_l (short.order_l ZW) ZW small bh
  let k : FullMap W B := ⟨k₀,kinj,kfull⟩
  obtain ⟨i,ig⟩ := actual_generic_full_map ZW ZE j (short.order_l ZW) Hsub small
  have align a : i.map (k.map a)=j.map a := by
    obtain ⟨t,ck,_,_⟩ := zf_check_l W ZW (small.proper b bh).1 a
    exact checked_name_matches_ground_anchor ZE ZW j (short.order_l ZW) Hsub small bh i ig ck (checks a t ck)
  obtain ⟨regB,strongB⟩ := small_inaccessible_l CW hw above sz low reg strong (short.order_l ZW) small bh k.map k.inj k.full checks
  have hwB := image_omega_l (hEN:=ZB.1) k.map k.inj k.full ZW (internal_foundation_l (short.order_l ZW) ZW small) hw
    (fun x=>KP.difference_exists_d (ZF.modelsKP ZB) x (k.map ω))
  obtain ⟨Y,rankB⟩ := ZF.v_exists_l JB ZB regB.isCardinal.1
  have DB := vp_rank_image_inaccessible CW CB k hw above reg strong rank DV hwB regB strongB rankB
  have UB := vp_rank_image_inaccessible CW CB k hw above reg strong rank UV hwB regB strongB rankB
  have toB := image_cond_order_l KW ZB.1 k.map k.inj k.full (tail'.order_l ZW)
  obtain ⟨G0,gsub,gp,g⟩ := vp_rank_window_generic Z CB ZE e i real dc real' hwB (k.mem.mpr above) regB strongB rankB DB UB
    ((align δ).trans eq) count toB (k.mem.mpr tD)
  obtain ⟨r,rg⟩ := actual_generic_full_map ZB ZE i toB gsub g
  have rground a y (h : Gval_d B (k.map D) (k.map U') (k.map D) (fun q=>E.mem (i.map q) (e.map G0)) a y) : r.map y=i.map a := by
    obtain ⟨v,t,vg,ck,cv⟩ := h
    exact checked_name_matches_ground_anchor ZE ZB i toB gsub g vg r rg ck cv
  obtain ⟨K₀,sub,hit,read,kg,s,sg,_⟩ := vp_actual_prefix_join_hit ZW ZE j short long hw hl fa (d:=d) hb top tail' pair' OP map graph small bh k checks i align g r rground
  have hcP := vp_countable_inaccessible_hc Z CW ZE e j hw above reg strong rank PV eq count
  exact ⟨K₀,sub,vp_hc_subset ZE real'.1 hcP sub,hit p c t pp ch gp joined,read,kg⟩

#print axioms vp_prefix_hit
end UltimateL.HODSeat.RelativeDegree.Vopenka
