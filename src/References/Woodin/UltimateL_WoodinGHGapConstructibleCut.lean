import UltimateL_WoodinGHCommonEntryTrace
import UltimateL_WoodinObstructionBuild
import YesMetaZFC.SetTheory.InnerModel.GCH.Model

/-! The nonconstructibility requirement on a missed *cut* real is not an
illusion caused by computing L at a short rank. Condensation is applied in
the ambient ZFC model to an internally countable transitive support. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable (d : RankCut Z) (k : (d.model Z).Models ZF)
local_alias "V" => d.model Z
local_alias "I" => kp_pair_l (ZF.modelsKP k)
local_alias "full" => rank_inclusion (v_transitive_l J d.rank) d.ne

include k in
theorem gh_countable_ordinal_in_cut {w : V.Domain} {b : M.Domain}
    (ob : M.IsOrdinal b) (bw : M.CardinalLessOrEqual J b w.val) : M.mem b d.X := by
  obtain ⟨a,ha⟩ := ZF.exists_hartogsNumber k I w
  have oa := (KP.kp_ord_image_l (ZF.modelsKP k) K (fun x : V.Domain => x.val)
    (fun _ _ e => Subtype.ext e) full (a:=a)).mp ha.1
  rcases KP.ordinal_trichotomy_l K ob oa with eq|ba|ab
  · exact eq.symm ▸ a.property
  · exact (v_transitive_l J d.rank) a.val a.property b ba
  obtain ⟨_,inj⟩ := ZF.exists_inclusionInjection Z J (ob.transitive.memberSubset ab)
  obtain ⟨_,bw'⟩ := bw
  obtain ⟨F,finj⟩ := ZF.exists_compositionInjection Z J inj bw'
  let G : V.Domain := ⟨F,graph_low Z d k finj.1⟩
  have gf : V.IsSetInjectionFromTo I G a w := by
    refine ⟨(cut_function_iff Z d k).mpr finj.1,?_⟩
    intro i j n ie je
    apply Subtype.ext
    exact finj.2 i.val j.val n.val ((rt_entry_l (v_transitive_l J d.rank) d.ne Z.1 i n G).mp ie)
      ((rt_entry_l (v_transitive_l J d.rank) d.ne Z.1 j n G).mp je)
  exact (KP.mem_irrefl_d (ZF.modelsKP k) a ((ha.2 a ha.1).mpr ⟨G,gf⟩)).elim

section ZFC
variable (C : M.Models ZFC)
local_alias "B" => ZFC.models_zf_l C
local_alias "B₀" => kp_pair_l (ZF.modelsKP B)

theorem gh_constructible_counted_height {w x : M.Domain} (hw : M.IsOmega w) (hcx : Kh_counted_d w x)
    (hx : L_d (M:=M) x) :
    ∃ b U, M.IsOrdinal b ∧ M.CardinalLessOrEqual B₀ b w ∧ Jh_value_d b U ∧ M.mem x U := by
  let zk := ZF.models_kpi_l B
  obtain ⟨a,Q,⟨ord,lev⟩,xq⟩ := hx
  obtain ⟨A,tr,⟨_,ai⟩,xa,_⟩ := gh_hull_support B hw hcx hcx
  obtainₛ T,cut := ⟪y ∈ A | y ∈ Q⟫
  have ta : M.MemberSubset T A := fun y yt => ((cut y).mp yt).1
  have tq : M.MemberSubset T Q := fun y yt => ((cut y).mp yt).2
  have xt := (cut x).mpr ⟨xa,xq⟩
  have tt : M.TransitiveSet T := fun y yt i iy => (cut i).mpr
    ⟨tr y (ta y yt) i iy,jh_value_transitive_l zk lev y (tq y yt) i iy⟩
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection B B₀ ta
  have inf : M.IsInfiniteCardinal B₀ w w := ⟨ZF.omega_cardinal_l B₀ B hw,ZF.exists_inclusionInjection B B₀ (fun _ => id)⟩
  obtain ⟨X,s,tx,⟨_,xinj⟩⟩ := Internal.s1_hull_l B₀ C hw inf ⟨x,xq⟩ tq
    (ZF.exists_compositionInjection B B₀ inc ai)
  obtain ⟨b,U,F,h,iso,⟨_,bi⟩,fix⟩ := jc_bounded_condensation_l zk ord lev s
  have xx := fix T tt tx x (tx x xt) (tt x xt)
  exact ⟨b,U,h.1,ZF.exists_compositionInjection B B₀ bi xinj,h.2,(iso.function.bound_l xx).2⟩

variable (c : RankCut B) (t : (c.model B).Models ZF)
local_alias "L" => c.model B
local_alias "J₀" => kp_pair_l (ZF.modelsKP t)

theorem gh_cut_constructible_real_iff {w R x : L.Domain} (rw : Baire_d J₀ w R)
    (xr : L.mem x R) : L_d (M:=L) x ↔ L_d (M:=M) x.val := by
  let memBoth := rank_inclusion (v_transitive_l B₀ c.rank) c.ne
  have ord (a : L.Domain) := KP.kp_ord_image_l (ZF.modelsKP t) (ZF.modelsKP B)
    (fun y : L.Domain => y.val) (fun _ _ e => Subtype.ext e) memBoth (a:=a)
  constructor
  · rintro ⟨a,U,⟨oa,val⟩,xt⟩
    exact ⟨a.val,U.val,⟨(ord a).mp oa,val.image_l (fun y : L.Domain => y.val)
      (fun _ _ e => Subtype.ext e) memBoth⟩,xt⟩
  intro con
  have real := cut_baire_up B c t rw
  have counted := (gh_counted_omega_reals B real.1).2 x.val (fn0_of_function_l (ZF.modelsKP B) ((real.2 x.val).mp xr))
  obtain ⟨b,U,ob,bw,lev,mem⟩ := gh_constructible_counted_height C real.1 counted con
  let b' : L.Domain := ⟨b,gh_countable_ordinal_in_cut B c t ob bw⟩
  obtain ⟨U',val⟩ := jh_value_exists_l (ZF.models_kpi_l t) b'
  have h := val.image_l (N:=M) (fun y : L.Domain => y.val) (fun _ _ e => Subtype.ext e) memBoth
  obtain rfl := jh_value_unique_l (ZF.models_kpi_l B) lev h
  exact ⟨b',U',⟨(ord b').mpr ob,val⟩,mem⟩
end ZFC

local_alias "H" => hod_model_l Z
local_alias "HZ" => ZFC.models_zf_l (hod_zfc Z)
theorem gh_hod_constructible_iff (x : H.Domain) :
    L_d (M:=H) x ↔ L_d (M:=M) x.val := by
  let i := ghHodIncl Z
  have ord (a : H.Domain) := KP.kp_ord_image_l (ZF.modelsKP HZ) K i.map i.inj i.full (a:=a)
  constructor
  · rintro ⟨a,U,⟨oa,val⟩,xt⟩
    exact ⟨a.val,U.val,⟨(ord a).mp oa,val.image_l (N:=M) i.map i.inj i.full⟩,xt⟩
  rintro ⟨a,U,⟨oa,val⟩,xt⟩
  let a' : H.Domain := ⟨a,hod_ordinal_l Z oa⟩
  obtain ⟨U',v⟩ := jh_value_exists_l (ZF.models_kpi_l HZ) a'
  have h := v.image_l (N:=M) i.map i.inj i.full
  obtain rfl := jh_value_unique_l (ZF.models_kpi_l Z) val h
  exact ⟨a',U',⟨(ord a').mpr oa,v⟩,xt⟩

theorem gh_missed_cut_real_nonconstructible
    (c : RankCut HZ) (t : (c.model HZ).Models ZF) {w R x : (c.model HZ).Domain}
    (rw : Baire_d (kp_pair_l (ZF.modelsKP t)) w R) (xr : (c.model HZ).mem x R)
    (miss : ¬ L_d (M:=c.model HZ) x) : ¬ L_d (M:=M) x.val.val := by
  intro con
  exact miss ((gh_cut_constructible_real_iff (hod_zfc Z) c t rw xr).mpr
    ((gh_hod_constructible_iff Z x.val).mpr con))

#print axioms gh_hod_constructible_iff
#print axioms gh_missed_cut_real_nonconstructible

#print axioms gh_countable_ordinal_in_cut
#print axioms gh_constructible_counted_height
#print axioms gh_cut_constructible_real_iff
end UltimateL.Intro.RankMarker
