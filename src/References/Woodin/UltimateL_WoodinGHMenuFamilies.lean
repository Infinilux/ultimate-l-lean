import UltimateL_WoodinGHAllFibers
import UltimateL_WoodinGHRudSupport
/-! Real-indexed presented families are closed under finite union.
One finite tagged menu, one output relation, and no uniform sequence
of thirteen certificates is assumed in the object model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g B H : M.Domain} (real : Baire_d J w R)
 (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

def GhRudFamily (w R θ B H : M.Domain) (family : M.Domain → Prop) : Prop :=
  ∃ (u : M.Domain → M.Domain) (test : M.Domain → M.Domain → Prop),
    (∀ a, M.mem a R → M.MemberSubset (u a) B) ∧ GhBinaryTest Z w R θ test ∧
    (∀ a b t, M.mem a R → Rd_entry_d b t H → (test a b ↔ M.mem t (u a))) ∧
    ∀ t, family t ↔ ∃ a, M.mem a R ∧ t=u a

include real ad dc th idx in
set_option maxHeartbeats 1250000 in
theorem gh_rud_family_union {A C : M.Domain → Prop}
    (first : GhRudFamily Z w R θ B H A) (second : GhRudFamily Z w R θ B H C) :
    GhRudFamily Z w R θ B H (fun t => A t ∨ C t) := by
  classical
  obtain ⟨u,ru,us,up,ur,ux⟩ := first
  obtain ⟨v,rv,vs,vp,vr,vx⟩ := second
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  let val k := if l k=f then u (r k) else v (r k)
  let test k b := (l k=f ∧ ru (r k) b) ∨ (l k≠f ∧ rv (r k) b)
  have rn k (kr : M.mem k R) := (real.2 _).mpr (fn0_function_l K (co.2.1.2.2 k (fn0_of_function_l K ((real.2 k).mp kr))))
  have p : GhBinaryTest Z w R θ test := by
    intro a b an bn
    have lt := gh_real_comp Z real co.1 an
    have rt := gh_real_comp Z real co.2.1 an
    have tag := gh_pc_const Z real ad dc th (gh_pc_unconditional_top Z real ad dc th) lt f
    exact gh_pc_or Z real ad dc th (gh_pc_and Z real ad dc th tag (up rt bn))
      (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th tag) (vp rt bn))
  refine ⟨val,test,?_,@p,?_,?_⟩
  · intro k kr; dsimp [val]; split <;> first | exact us _ (rn k kr) | exact vs _ (rn k kr)
  · intro k b t kr bt; by_cases lf : l k=f
    · simpa [val,test,lf] using ur (r k) b t (rn k kr) bt
    · simpa [val,test,lf] using vr (r k) b t (rn k kr) bt
  · intro t
    constructor
    · rintro (ta|tc)
      · obtain ⟨p,pr,rfl⟩ := (ux t).mp ta
        obtain ⟨k,kf,lf,rp⟩ := co.2.2 f p idx.fst (fn0_of_function_l K ((real.2 p).mp pr))
        exact ⟨k,(real.2 k).mpr (fn0_function_l K kf),by simp [val,lf,rp]⟩
      · obtain ⟨p,pr,rfl⟩ := (vx t).mp tc
        obtain ⟨k,kf,lg,rp⟩ := co.2.2 g p idx.snd (fn0_of_function_l K ((real.2 p).mp pr))
        exact ⟨k,(real.2 k).mpr (fn0_function_l K kf),by simp [val,lg,rp,Ne.symm (gh_index_distinct Z real.1 idx)]⟩
    · rintro ⟨k,kr,rfl⟩
      by_cases lf : l k=f
      · exact Or.inl ((ux _).mpr ⟨r k,rn k kr,by simp [val,lf]⟩)
      · exact Or.inr ((vx _).mpr ⟨r k,rn k kr,by simp [val,lf]⟩)

def GhRudOutcome (T : M.Domain) (k : Rd_sym) (t : M.Domain) : Prop :=
   ∃ a b c, M.mem a T ∧ M.mem b T ∧ M.mem c T ∧ Rd_fun_d k a b c t

include real ad dc th idx in
theorem gh_rud_family_menu {T e : M.Domain}
    (one : ∀ k : Rd_sym, GhRudFamily Z w R θ B H (fun t => t=e ∨ GhRudOutcome (M:=M) T k t)) :
    GhRudFamily Z w R θ B H (fun t => t=e ∨ ∃ k : Rd_sym, GhRudOutcome (M:=M) T k t) := by
  have fin (L : List Rd_sym) (y : Rd_sym) :
      GhRudFamily Z w R θ B H (fun t => t=e ∨ ∃ k ∈ y::L, GhRudOutcome (M:=M) T k t) := by
    induction L generalizing y with
    | nil => simpa using one y
    | cons k L ih =>
      have u := gh_rud_family_union Z real ad dc th idx (one y) (ih k)
      apply (show (fun t => (t=e ∨ GhRudOutcome (M:=M) T y t) ∨
        (t=e ∨ ∃ j ∈ k::L, GhRudOutcome (M:=M) T j t)) =
        (fun t => t=e ∨ ∃ j ∈ y::k::L, GhRudOutcome (M:=M) T j t) from ?_) ▸ u
      funext t; apply propext; simp only [List.mem_cons]; grind
  let L : List Rd_sym := [.diff,.prod,.mid,.last,.union,.range,.mem,.fibers,.opair,.triple,.adj,.fiber]
  have every (k : Rd_sym) : k∈(Rd_sym.pair::L) := by cases k <;> simp [L]
  simpa only [every, true_and] using fin L .pair
#print axioms gh_rud_family_menu
end UltimateL.Intro.RankMarker
