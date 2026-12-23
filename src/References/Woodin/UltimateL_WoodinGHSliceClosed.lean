import UltimateL_WoodinGHSliceReads

/-! Reading the row at a variable digit is a closed condition on two real inputs. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

variable (ox : Od_d X) (cover : GhPoolCover Z R X)
    {q H U L J₀ : M.Domain} {test : M.Domain → M.Domain → Prop}
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded Pmax
variable {N z : M.Domain} (np : Npair_d J w N) (onp : Od_d N) (zw : M.mem z w)
    {l r s a b u : M.Domain → M.Domain}
    (sn : GhRealName (M := M) w s) (an : GhRealName (M := M) w a)
    (bn : GhRealName (M := M) w b) (coord : GhCoordinates (M := M) w l r)

set_predicate GhRowAt / ghRowAt_m (w N z s b v) in M using Z, J, Z.1 :=
  ⟪∃ k ∈ w, rd_entry0_sat_l(z,k,b) ∧ GhUnpack(w,N,s,k,v)⟫

include real np zw sn bn in
theorem gh_row_closed (un : GhRealName (M := M) w u) :
    GhPairClosed (M := M) w (fun x y => GhRowAt Z w N z (s x) (b x) (u y)) := by
  intro x y xf yf h
  have bf := bn.2.2 x xf
  obtain ⟨k,kw,head⟩ := bf.2.1 z zw
  obtain ⟨n,nw,pin⟩ := gh_named_digit Z real bn xf zw
  refine ⟨k,kw,head,?_⟩
  intro i iw j jw
  obtain ⟨t,tw,p⟩ := np_total_l J np kw iw
  obtain ⟨m,mw,src⟩ := gh_named_digit Z real sn xf tw
  obtain ⟨e,ew,out⟩ := gh_named_digit Z real un yf iw
  obtain ⟨d,dw,nd,md⟩ := gh_max_nat Z (real.1.isOrdinal K) nw mw
  obtain ⟨f,fw,df,ef⟩ := gh_max_nat Z (real.1.isOrdinal K) dw ew
  obtain ⟨x',y',xf',yf',aa,bb,k',_,head',read⟩ := h f fw
  have ad' := gh_near_down df aa
  obtain rfl := (fn0_function_l K bf).1.2 z k k' head ((pin x' xf' (gh_near_down nd ad') k').mpr head')
  have law v : (∃ t', M.mem t' w ∧ Np_d J N k i t' ∧ Rd_entry_d t' j v) ↔ Rd_entry_d t j v := by
    refine ⟨?_,fun a => ⟨t,tw,p,a⟩⟩
    rintro ⟨_,_,e,a⟩
    exact (np_unique_l J np e p) ▸ a
  exact (out y' yf' (gh_near_down ef bb) j).trans ((read i iw j jw).trans
    ((law _).trans ((src x' xf' (gh_near_down md ad') j).symm.trans (law _).symm)))

include Z in
theorem gh_names_closed (hw : M.IsOmega w) (sn : GhStable (M := M) w s)
    (un : GhStable (M := M) w u) :
    GhPairClosed (M := M) w (fun x y => s x = u y) := by
  intro x y xf yf h
  apply Z.1.eq_of_same_members
  intro d
  obtain ⟨n,nw,l⟩ := sn x xf d
  obtain ⟨m,mw,r⟩ := un y yf d
  obtain ⟨k,kw,nk,mk⟩ := gh_max_nat Z (hw.isOrdinal K) nw mw
  obtain ⟨x',y',fx,fy,p,q,e⟩ := h k kw
  refine (l x' fx (gh_near_down nk p)).trans ?_
  rw [e]
  exact (r y' fy (gh_near_down mk q)).symm

#print axioms gh_row_closed
#print axioms gh_names_closed
end UltimateL.Intro.RankMarker
