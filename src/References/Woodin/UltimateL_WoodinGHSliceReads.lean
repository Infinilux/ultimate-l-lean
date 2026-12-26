import UltimateL_WoodinGHEscapeDerivation
import UltimateL_WoodinGHTemplateTests

/-! Rows of the real coding an internal sequence, with an explicit continuity lemma. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax
variable (np : Npair_d J w N) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (resp : GhResponses (M := M) w R L) (chart : M.IsSetFunction J G)
variable {s v k d p t e o : M.Domain}

include real np in
theorem gh_row_real (sr : M.mem s R) (kw : M.mem k w) :
    ∃ v, M.mem v R ∧ GhUnpack Z w N s k v := by
  have sf := (real.2 s).mp sr
  obtainₛ (point) v,vf,read := ⟪i ∈ w ↦ j ∈ w | ∃ t ∈ w,
    Np_d(N,k,i,t) ∧ rd_entry0_sat_l(t,j,s)⟫ using J
  case value =>
    intro i iw
    obtain ⟨t,tw,h⟩ := np_total_l J np kw iw
    obtain ⟨j,jw,tj⟩ := sf.2.2 t tw
    refine ⟨j,jw,⟨t,tw,h,tj⟩,?_⟩
    rintro l ⟨u,_,ku,ul⟩
    obtain rfl := np_unique_l J np h ku
    exact sf.1.2 t j l tj ul
  exact ⟨v,(real.2 v).mpr vf,fun i iw j _ => (read i j).trans (and_iff_right iw)⟩

include real np in
theorem gh_rows_ext (sr : M.mem s R) (tr : M.mem t R)
    (rows : ∀ k, M.mem k w → ∃ v, GhUnpack Z w N s k v ∧ GhUnpack Z w N t k v) : s = t := by
  have sf := fn0_of_function_l K ((real.2 s).mp sr)
  apply sf.ext_l Z.1 (fn0_of_function_l K ((real.2 t).mp tr))
  intro n nw
  obtain ⟨k,i,kw,iw,h⟩ := np_surj_l J np nw
  obtain ⟨v,u,m⟩ := rows k kw
  obtain ⟨j,jw,nj⟩ := sf.2.1 n nw
  obtain ⟨l,_,p,lj⟩ := (m i iw j jw).mp ((u i iw j jw).mpr ⟨n,nw,h,nj⟩)
  exact ⟨j,nj,(np_unique_l J np p h) ▸ lj⟩

include real in
theorem gh_named_digit {u : M.Domain → M.Domain} (a : GhRealName (M := M) w u)
    (xf : Fn0_d w w x) (iw : M.mem i w) :
    ∃ n, M.mem n w ∧ ∀ y, Fn0_d w w y → GhNear (M := M) n x y →
      ∀ j, Rd_entry_d i j (u x) ↔ Rd_entry_d i j (u y) := by
  obtain ⟨m,im,mw⟩ := real.1.1.2 i iw
  obtain ⟨n,nw,h⟩ := gh_name_continuous Z real a xf m mw
  exact ⟨n,nw,fun y yf near => h y yf near i im.predecessor_mem⟩

include real in
theorem gh_coordinates_split : ∃ l r, GhCoordinates (M := M) w l r ∧
    ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x) := by
  obtain ⟨L,H,d,ol,oh⟩ := gh_od_clocks Z real.1
  obtain ⟨l,a,u⟩ := gh_coordinate Z real d.1 ol
  obtain ⟨r,b,v⟩ := gh_coordinate Z real d.2.1 oh
  have spl x (xf : Fn0_d w w x) : GhSplit Z w x (l x) (r x) := ⟨L,H,d,u x xf,v x xf⟩
  refine ⟨l,r,⟨a,b,?_⟩,spl⟩
  intro x y xf yf
  obtain ⟨t,tr,h⟩ := gh_split_pair Z real ((real.2 x).mpr (fn0_function_l K xf))
    ((real.2 y).mpr (fn0_function_l K yf))
  have tf := fn0_of_function_l K ((real.2 t).mp tr)
  exact ⟨t,tf,gh_split_eq Z real.1 (spl t tf) h⟩

#print axioms gh_row_real
#print axioms gh_rows_ext
#print axioms gh_named_digit
#print axioms gh_coordinates_split
end UltimateL.Intro.RankMarker
