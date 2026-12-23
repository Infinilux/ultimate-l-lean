import UltimateL_WoodinGHCutComparison

/-! A single truncated comparison recognizes the exact fiber at its upper bound. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

variable {η : M.Domain} (ord : M.IsOrdinal η) (rank : M.IsSetFunctionFromTo J F R η)
    (eval : GhResponseTest Z w R θ P)
variable (cmp : GhBinaryTest Z w R θ (GhRankLt (M := M) η F))
variable (onto : ∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F)

variable {ρ h₀ : M.Domain}
    (tags : GhTags (M := M) R a b t u)
    (response : GhResponses (M := M) w R P)
    (emits : ∀ p y, Rd_entry_d p y D ↔ M.mem p R ∧ M.mem y R ∧ GhEmit Z w R a p y)

variable (runs : ∀ p y, M.mem p R → M.mem y R → ∀ i, Rd_entry_d y i F →
    ∀ E, GhCutEdges Z w R η F P a b t u i E →
      (Rd_entry_d p y U ↔ GhFiniteRun Z w R N D E z p y))

variable (less : GhBinaryTest Z w R θ (GhCutLess (M := M) η F o))

include ord rank in
theorem gh_cut_equal (yr : M.mem y R) (ot : M.mem o η) (xo : Rd_entry_d x o F) :
    (¬ GhCutLess (M := M) η F o y x ∧ ¬ GhCutLess (M := M) η F o x y) ↔ Rd_entry_d y o F := by
  constructor
  · rintro ⟨left,right⟩
    obtain ⟨i,it,yi⟩ := rank.2.2 y yr
    rcases KP.ordinal_trichotomy_l K (ord.mem it) (ord.mem ot) with rfl|io|oi
    · exact yi
    · exact (left ⟨i,it,yi,o,ot,xo,io,fun oi =>
        KP.mem_irrefl_d K i ((ord.mem it).transitive o oi i io)⟩).elim
    exact (right ⟨o,ot,xo,i,it,yi,oi,KP.mem_irrefl_d K _⟩).elim
  · intro yo
    constructor
    · rintro ⟨i,_,yi,j,_,xj,ij,_⟩
      obtain rfl := rank.1.2 _ _ _ yo yi
      obtain rfl := rank.1.2 _ _ _ xo xj
      exact KP.mem_irrefl_d K _ ij
    · rintro ⟨i,_,xi,j,_,yj,ij,_⟩
      obtain rfl := rank.1.2 _ _ _ xo xi
      obtain rfl := rank.1.2 _ _ _ yo yj
      exact KP.mem_irrefl_d K _ ij

include real ad dc th coord top ord rank onto less in
theorem gh_pc_cut_fiber (ot : M.mem o η) (na : GhRealName (M := M) w α) :
    GhPointclass Z w R θ (fun y => Rd_entry_d (α y) o F) := by
  obtain ⟨v,vr,vo⟩ := onto o ot
  let ok y x := x = v ∧ ¬ GhCutLess (M := M) η F o (α y) x ∧ ¬ GhCutLess (M := M) η F o x (α y)
  have al := gh_real_comp Z real na coord.1
  have pts := gh_pc_and Z real ad dc th (gh_pc_const Z real ad dc th top coord.2.1 v)
    (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th (less al coord.2.1))
      (gh_pc_not Z real ad dc th (less coord.2.1 al)))
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th coord (body := ok) pts)
  intro y yf
  have yr := (real.2 _).mpr (fn0_function_l K (na.2.2 y yf))
  have h := gh_cut_equal Z ord rank yr ot vo
  exact ⟨fun ⟨_,_,rfl,k⟩ => h.mp k,fun r => ⟨v,vr,rfl,h.mpr r⟩⟩

#print axioms gh_cut_equal
#print axioms gh_pc_cut_fiber
end UltimateL.Intro.RankMarker
