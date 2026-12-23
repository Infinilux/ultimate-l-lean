import UltimateL_WoodinGHAnchorCode
/-! Adjoin a whole family of subsets to a presented transitive carrier.
The four old/new incidence relations are represented by one genuine
set of native edge words. No choice of a representative for a new set
is needed. The result is a graph on the two specified name tags. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_adj_unpair_real {w f g c : M.Domain} (idx : Kc_index_d J w f g)
    (cf : Fn0_d w w c) : ∃ a b, Fn0_d w w a ∧ Fn0_d w w b ∧ GhCodePair w f g a b c := by
  obtain ⟨a,ca⟩ := cp0_exists_l K cf idx.fst
  obtain ⟨b,cb⟩ := cp0_exists_l K cf idx.snd
  exact ⟨a,b,ca.1,cb.1,cf,fun _ _ _ _ _ _ _ _ ia ib ic =>
    ⟨(ca.value_l cf idx.fst ic).mp ia,(cb.value_l cf idx.snd ic).mp ib⟩⟩

def GhAdjRep (R : M.Domain) (edge rule : M.Domain → M.Domain → Prop) (k a : M.Domain) : Prop :=
  ∀ b, M.mem b R → (edge b a ↔ rule k b)

/-- A true branch indicates a new set parameter; a false branch an old
graph name. A new set which has no old representative cannot be a
member of another new set, since all new sets are subsets of T. -/
def GhAdjEdge (R : M.Domain) (edge rule : M.Domain → M.Domain → Prop) :
    Bool → Bool → M.Domain → M.Domain → Prop
  | false, false, a, b => edge a b
  | false, true, a, b => rule b a
  | true, false, a, b => ∃ v, M.mem v R ∧ GhAdjRep (M := M) R edge rule a v ∧ edge v b
  | true, true, a, b => ∃ v, M.mem v R ∧ GhAdjRep (M := M) R edge rule a v ∧ rule b v

variable {w R θ f g E P T F : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)
    {rel test : M.Domain → M.Domain → Prop}

include real ad dc th in
theorem gh_presented_edges_pc (pres : GhPresented Z w R θ E)
    (read : ∀ a b, rel a b ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c E) :
    GhBinaryTest Z w R θ rel := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  intro α β na nb
  let body x c := GhCodePair w f g (α x) (β x) c ∧ M.mem c E
  have p := gh_pc_ex Z real ad dc th co (body := body)
    (gh_pc_and Z real ad dc th (gh_pc_name_pair Z real ad dc th top (gh_real_comp Z real na co.1)
      (gh_real_comp Z real nb co.1) co.2.1 f g)
      (gh_pc_subst Z real ad dc th co.2.1 (h := fun c => M.mem c E) ⟨E,pres,fun _ _ => Iff.rfl⟩))
  refine gh_pc_congr Z p ?_
  intro x xf
  rw [read]
  have ar := (real.2 _).mpr (fn0_function_l K (na.2.2 x xf))
  have br := (real.2 _).mpr (fn0_function_l K (nb.2.2 x xf))
  exact ⟨fun ⟨c,_,pair,ce⟩ => ⟨ar,br,c,pair,ce⟩,
    fun ⟨_,_,c,pair,ce⟩ => ⟨c,(real.2 _).mpr (fn0_function_l K pair.1),pair,ce⟩⟩

include real ad dc th in
theorem gh_adj_rep_pc (er : GhBinaryTest Z w R θ rel) (pr : GhBinaryTest Z w R θ test) :
    GhBinaryTest Z w R θ (GhAdjRep (M := M) R rel test) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  intro α β na nb
  exact gh_pc_all Z real ad dc th co (body := fun x y => rel y (β x) ↔ test (α x) y)
    (gh_pc_iff Z real ad dc th (er co.2.1 (gh_real_comp Z real nb co.1))
      (pr (gh_real_comp Z real na co.1) co.2.1))

include real ad dc th in
theorem gh_adj_edge_pc (er : GhBinaryTest Z w R θ rel) (pr : GhBinaryTest Z w R θ test)
    (i j : Bool) : GhBinaryTest Z w R θ (GhAdjEdge (M := M) R rel test i j) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  intro α β na nb
  have eq : GhBinaryTest Z w R θ (GhAdjRep (M := M) R rel test) := @gh_adj_rep_pc _ Z w R θ real ad dc th rel test @er @pr
  cases i <;> cases j
  · exact er na nb
  · exact pr nb na
  · exact gh_pc_ex Z real ad dc th co (body := fun x v => GhAdjRep (M := M) R rel test (α x) v ∧ rel v (β x))
      (gh_pc_and Z real ad dc th (eq (gh_real_comp Z real na co.1) co.2.1) (er co.2.1 (gh_real_comp Z real nb co.1)))
  · exact gh_pc_ex Z real ad dc th co (body := fun x v => GhAdjRep (M := M) R rel test (α x) v ∧ test (β x) v)
      (gh_pc_and Z real ad dc th (eq (gh_real_comp Z real na co.1) co.2.1) (pr (gh_real_comp Z real nb co.1) co.2.1))

def GhAdjTagged (w R f g : M.Domain) (edge rule : M.Domain → M.Domain → Prop) (a b : M.Domain) : Prop :=
  ∃ i j : Bool, ∃ p, M.mem p R ∧ ∃ q, M.mem q R ∧
    GhCodePair w f g p (ghAnchorTag (M := M) f g i) a ∧
    GhCodePair w f g q (ghAnchorTag (M := M) f g j) b ∧
    GhAdjEdge (M := M) R edge rule i j p q

include real ad dc th idx in
set_option maxHeartbeats 1500000 in
theorem gh_adjoin_family_word_code (er : GhBinaryTest Z w R θ rel) (pr : GhBinaryTest Z w R θ test) :
    ∃ X, GhPresented Z w R θ X ∧ ∀ a b c, M.mem a R → M.mem b R → GhCodePair w f g a b c →
      (M.mem c X ↔ GhAdjTagged (M := M) w R f g rel test a b) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have tag (i) : M.mem (ghAnchorTag (M := M) f g i) R := by
    cases i with
    | false => exact (real.2 f).mpr (fn0_function_l K idx.fst)
    | true => exact (real.2 g).mpr (fn0_function_l K idx.snd)
  have bol {h : Bool → M.Domain → Prop} (p : ∀ i, GhPointclass Z w R θ (h i)) :
      GhPointclass Z w R θ (fun x => ∃ i, h i x) := by
    apply gh_pc_congr Z (gh_pc_or Z real ad dc th (p false) (p true))
    intro x _
    exact ⟨fun h => h.elim (fun u => ⟨false,u⟩) (fun u => ⟨true,u⟩),
      fun ⟨i,h⟩ => by cases i <;> first | exact Or.inl h | exact Or.inr h⟩
  have pack : GhBinaryTest Z w R θ (GhAdjTagged (M := M) w R f g rel test) := by
    intro α β na nb
    apply bol
    intro i
    apply bol
    intro j
    exact gh_pc_tagged_relation Z real ad dc th co top (Q := GhAdjEdge (M := M) R rel test i j)
      (@gh_adj_edge_pc _ Z w R θ real ad dc th rel test @er @pr i j)
      f g (tag i) (tag j) na nb
  obtain ⟨X,xp,rd⟩ := gh_pc_paired_image Z real ad dc th co top (Q := GhAdjTagged (M := M) w R f g rel test) @pack f g
  refine ⟨X,xp,?_⟩
  intro a b c ar br pair
  refine (rd c pair.1).trans ⟨?_,fun s => ⟨a,ar,b,br,pair,s⟩⟩
  rintro ⟨u,ur,v,vr,p,ok⟩
  have rf z (zr : M.mem z R) := fn0_of_function_l K ((real.2 z).mp zr)
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf u ur) (rf v vr) pair p
  exact ok

#print axioms gh_adjoin_family_word_code
end UltimateL.Intro.RankMarker
