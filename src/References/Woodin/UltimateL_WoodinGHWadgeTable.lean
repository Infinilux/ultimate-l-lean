import UltimateL_WoodinGHNormalize
import UltimateL_WoodinGHContinuous

/-! Downward closure under the actual signed reductions, including
arbitrary real parameters in the continuous maps. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {ω R θ A E J₀ : M.Domain} (real : Baire_d J ω R) (ad : AD_d J) (dc : Dc_d J ω)
    (th : Theta J R θ)

open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction
variable {I f : M.Domain} (index : Fseq_space_d J ω ω I)

include real index in
theorem gh_map_pair (map : Map (M := M) ω R f) :
    ∃ B, ∀ x y, Fn0_d ω ω x → Fn0_d ω ω y →
      (GhClosedPair (M := M) ω B x y ↔ Rd_entry_d x y f) := by
  obtainₛ B,_rel,b := ⟪s,t ∈ I | GhCompatible(R,f,s,t)⟫ using J
  refine ⟨B,?_⟩
  intro x y xf yf
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  have yr := (real.2 y).mpr (fn0_function_l K yf)
  refine ⟨?_,fun xy n s t nw sf sx tf ty => (b s t).mpr
    ⟨(index s).mpr ⟨n,nw,fn0_function_l K sf⟩,(index t).mpr ⟨n,nw,fn0_function_l K tf⟩,
      x,xr,y,yr,sx,ty,xy⟩⟩
  intro h
  obtain ⟨z,zr,xz⟩ := map.1.2.1 x xr
  have zf := fn0_of_function_l K ((real.2 z).mp zr)
  have agree i (iw : M.mem i ω) a (ia : Rd_entry_d i a z) : Rd_entry_d i a y := by
    obtain ⟨m,mw,mod⟩ := map.2 x xr z zr xz i iw
    obtain ⟨l,il,lw⟩ := real.1.1.2 i iw
    obtain ⟨n,nw,mn,ln⟩ := gh_max_nat Z (real.1.isOrdinal K) mw lw
    obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K xf) nw
    obtain ⟨t,tf,tc,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K yf) nw
    have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sc
    have ty := (ds_restrict_iff_l J tf (fn0_function_l K yf).1).mp tc
    have sn := fn0_of_function_l K sf
    have tn := fn0_of_function_l K tf
    obtain ⟨u,ur,v,vr,su,tv,uv⟩ := ((b s t).mp (h n s t nw sn sx tn ty)).2.2
    have uf := fn0_of_function_l K ((real.2 u).mp ur)
    have vf := fn0_of_function_l K ((real.2 v).mp vr)
    have p := gh_near_prefix Z sn xf uf sx su
    have q := gh_near_prefix Z tn yf vf ty tv
    exact (q i (ln i il.predecessor_mem) a).mpr
      (mod u ur v vr uv (fun j jm c => (p j (mn j jm) c).mp) a ia)
  have eq : z = y := by
    apply (fn0_function_l K zf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K yf).1.1
    intro i a
    refine ⟨fun ia => agree i (zf.bound_l ia).1 a ia,fun ia => ?_⟩
    have iw := (yf.bound_l ia).1
    obtain ⟨c,_,ic⟩ := zf.2.1 i iw
    exact ((fn0_function_l K yf).1.2 i c a (agree i iw c ic) ia) ▸ ic
  exact eq ▸ xz

include real ad dc th index in
theorem gh_presented_preimage (pos : GhPresented Z ω R θ E) (cont : Cont_d J I R f)
    (ip : Ip_d J R f E A) : GhPresented Z ω R θ A := by
  obtain ⟨B,guard⟩ := gh_map_pair Z real index ((gh_continuous_iff_prefix_map Z real index).mp cont)
  refine (gh_plain_project Z real ad dc th (gh_denormalize Z real ad dc th pos)
    (fun x xa => ((ip x).mp xa).1) (J₀ := B) ?_).1
  intro x xf
  refine (ip x).trans ⟨?_,?_⟩
  · rintro ⟨_,y,xy,ye⟩
    have yf := fn0_of_function_l K ((real.2 y).mp (cont.1.output_mem_of_pairMember xy))
    exact ⟨y,yf,(guard x y xf yf).mpr xy,ye⟩
  · rintro ⟨y,yf,h,ye⟩
    exact ⟨(real.2 x).mpr (fn0_function_l K xf),y,(guard x y xf yf).mp h,ye⟩

include real ad dc th index in
theorem gh_presented_down (pos : GhPresented Z ω R θ E)
    (le : GhSignedReducible Z R I A E) : GhPresented Z ω R θ A := by
  rcases le with ⟨f,h,g⟩|⟨D,f,c,h,g⟩
  · exact gh_presented_preimage Z real ad dc th index pos h g
  · exact gh_presented_preimage Z real ad dc th index (gh_plain_complement Z real ad dc th pos c).1 h g

#print axioms gh_map_pair
#print axioms gh_presented_preimage
#print axioms gh_presented_down
end UltimateL.Intro.RankMarker
