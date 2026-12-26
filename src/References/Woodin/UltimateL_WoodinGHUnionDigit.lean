import UltimateL_WoodinGHUnionJumpBound

/-! Testing agreement at a variable digit and on a variable finite prefix with real codes for the indices. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable {m₀ : M.Domain → M.Domain} (zw : M.mem z w)
    (out : ∀ x, Fn0_d w w x → Rd_entry_d z (m₀ x) x)

include real ad dc th zw out in
set_option maxHeartbeats 2850000 in
theorem gh_union_digit_pc {a b c} (na : GhRealName (M:=M) w a) (nb : GhRealName (M:=M) w b)
    (nc : GhRealName (M:=M) w c) :
    GhPointclass Z w R θ (fun x => MatchAt (M:=M) (m₀ (a x)) (b x) (c x)) := by
  obtain ⟨G,_,ea⟩ := na.1
  obtain ⟨H,_,eb⟩ := nb.1
  obtain ⟨T,_,ec⟩ := nc.1
  obtainₛ A,law := ⟪x ∈ R | ∃ p q r i, rd_entry0_sat_l(x,p,G) ∧ rd_entry0_sat_l(x,q,H) ∧
    rd_entry0_sat_l(x,r,T) ∧ rd_entry0_sat_l(z,i,p) ∧
    ∀ j, rd_entry0_sat_l(i,j,q) → rd_entry0_sat_l(i,j,r)⟫
  refine gh_pc_closed Z real ad dc th (gh_pc_unconditional_top Z real ad dc th) (A:=A) ?_ ?_
  · intro x xf
    refine (law x).trans ⟨?_,fun h => ⟨(real.2 x).mpr (fn0_function_l K xf),a x,b x,c x,m₀ (a x),
      (ea x xf _).mpr rfl,(eb x xf _).mpr rfl,(ec x xf _).mpr rfl,out _ (na.2.2 x xf),h⟩⟩
    rintro ⟨_,p,q,r,i,xp,xq,xr,zi,t⟩
    obtain rfl := (ea x xf p).mp xp
    obtain rfl := (eb x xf q).mp xq
    obtain rfl := (ec x xf r).mp xr
    obtain rfl := gh_digit_eq Z out (na.2.2 x xf) zi
    exact t
  intro x xf lim
  have ax := na.2.2 x xf
  have iz := out _ ax
  have iw := (ax.bound_l iz).2
  obtain ⟨m,mw,h⟩ := gh_named_digit Z real na xf zw
  obtain ⟨n,nw,u⟩ := gh_named_digit Z real nb xf iw
  obtain ⟨p,pw,v⟩ := gh_named_digit Z real nc xf iw
  obtain ⟨e,ew,ne,pe⟩ := gh_max_nat Z (real.1.isOrdinal K) nw pw
  obtain ⟨k,kw,mk,ek⟩ := gh_max_nat Z (real.1.isOrdinal K) mw ew
  obtain ⟨y,yf,near,hit⟩ := lim k kw
  have eq := gh_digit_eq Z out (na.2.2 y yf) ((h _ yf (gh_near_down mk near) _).mp iz)
  rw [eq] at hit
  exact fun i xi => (v _ yf (gh_near_down pe (gh_near_down ek near)) i).mpr
    (hit i ((u _ yf (gh_near_down ne (gh_near_down ek near)) i).mp xi))

include real ad dc th zw out in
theorem gh_union_initial_pc {a b c} (na : GhRealName (M:=M) w a) (nb : GhRealName (M:=M) w b)
    (nc : GhRealName (M:=M) w c) :
    GhPointclass Z w R θ (fun x => Initial (M:=M) (m₀ (a x)) (b x) (c x)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have pc := gh_pc_less Z real ad dc th zw (gh_pc_unconditional_top Z real ad dc th) out
    co.2.1 (gh_real_comp Z real na co.1)
  have same := gh_union_digit_pc Z real ad dc th zw out co.2.1 (gh_real_comp Z real nb co.1)
    (gh_real_comp Z real nc co.1)
  apply gh_pc_congr Z (gh_pc_all_nat Z real ad dc th zw co out (body:=fun x i =>
    M.mem i (m₀ (a x)) → MatchAt (M:=M) i (b x) (c x)) (gh_pc_imp Z real ad dc th pc same))
  intro x xf
  have af := na.2.2 x xf
  have nw := (af.bound_l (out _ af)).2
  exact ⟨fun h i hi => h i ((real.1.isOrdinal K).transitive _ nw _ hi) hi,
    fun h i _ hi => h i hi⟩

#print axioms gh_union_digit_pc
#print axioms gh_union_initial_pc
end UltimateL.Intro.RankMarker
