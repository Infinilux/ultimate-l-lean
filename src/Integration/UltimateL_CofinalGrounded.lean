import UltimateL_GroundedGammaMatch
import UltimateL_RQWordOrbit
import UltimateL_SteelOldSupport
import UltimateL_TdGroundSound
import YesMetaZFC.SetTheory.Stationary.CountableSharpMeasured

/-!
# Recovering cofinally complete ground systems in arbitrary generic extensions

The extension may use its own support, predecessor, labelling and measure
graph. A single completeness test covering both κ and the old power set
of the forcing suffices. Only individual rows descend to the ground.
The sequence of rows remains a set of the extension.
-/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include C in
private theorem above_two {α β : M.Domain} (oa : M.IsOrdinal α) (ob : M.IsOrdinal β) :
    ∃ γ, M.IsOrdinal γ ∧ M.mem α γ ∧ M.mem β γ := by
  let kp := ZF.modelsKP Z
  rcases KP.ordinal_trichotomy_l kp oa ob with rfl | lt | gt
  · obtain ⟨γ,h⟩ := KP.exists_successor kp α
    exact ⟨γ,KP.successor_isOrdinal kp oa h,h.predecessor_mem,h.predecessor_mem⟩
  · obtain ⟨γ,h⟩ := KP.exists_successor kp β
    exact ⟨γ,KP.successor_isOrdinal kp ob h,(h α).mpr (.inl lt),h.predecessor_mem⟩
  · obtain ⟨γ,h⟩ := KP.exists_successor kp α
    exact ⟨γ,KP.successor_isOrdinal kp oa h,h.predecessor_mem,(h β).mpr (.inl gt)⟩

variable {P U w : M.Domain} {G : M.Domain → Prop}
    (o : Cond_order_d M P U P) (g : Generic_d M P U P G)
local_alias "D" => extension_l M Z P U P G
local_alias "ZD" => preserves_zf_l o Z g
local_alias "ID" => kp_pair_l (ZF.modelsKP ZD)
variable (e : FullMap M D) (ground : ∀ x, Gval_d M P U P G x (e.map x))

include o g ground in
/-- Take the old trace and prove that the original ultrafilter equals its
canonical lift. Maximality upgrades the inclusion of the generated basis. -/
theorem ground_generated_of_complete {X κ B T : M.Domain} {ν : D.Domain}
    (ok : M.IsOrdinal κ) (small : M.mem B κ) (size : M.CardinalLessOrEqual I P B)
    (pow : M.IsPowerSetOf T P) (u : FilterZF.Maximal_d (ℳ := D) (e.map X) ν)
    (ck : CompleteOn (M := D) (e.map κ) ν) (ct : CompleteOn (M := D) (e.map T) ν) :
    ∃ μ, (FilterZF.Maximal_d (ℳ := M) X μ ∧ Ed_complete_d κ X μ) ∧
      GroundGenerated e X μ ν := by
  obtain ⟨μ,tr⟩ := old_trace Z C o g e ground pow u ct
  have um := OldTrace.maximal Z e ZD tr u
  have cm := CompleteOn.toEdComplete Z ok (OldTrace.complete Z e ZD tr u ck) um.1
  obtain ⟨i,hi⟩ := size
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨j,checks,_,_⟩ := check_map_l o Z g hp
  have eq : j = e.map :=
    funext fun x => (gval_check_map_l o Z g hp j checks _ _).mp (ground x)
  subst j
  obtain ⟨V,uv,_,basis,_⟩ := sm_complete_l C o g hp e.inj e.full checks small hi um cm
  have le : D.MemberSubset V ν := by
    intro A hA
    obtain ⟨sub,H,hH,ha⟩ := (basis A).mp hA
    exact u.1.2.2.1 _ _ ((tr H).mp hH).2 ha sub
  have ge := uv.2.2 ν u.1 u.2.1 le
  exact ⟨μ,⟨um,cm⟩,u,fun A => (Iff.intro (ge A) (le A)).trans (basis A)⟩

include o g ground in
/-- Use a checked ordinal to code the new support. Prefix truncation on
tagged orbits replaces the possibly new predecessor by a checked one.
Reindex the graph on the checked enumeration of finite strings. -/
theorem checked_support_of_represents (hw : M.IsOmega w) {R A L : D.Domain}
    (rep : Represents (M := D) (e.map w) R A L) :
    ∃ X p Q, Fn0_d (M := M) X X p ∧ Labels (M := M) w Q ∧
      RepresentsOn (M := D) (e.map w) R A L (e.map X) (e.map p) (e.map Q) := by
  obtain ⟨Y,q,r,S,F,labels,fr,rest⟩ := rep
  have orig : RepresentsOn (M := D) (e.map w) R A L Y r q := ⟨S,F,rest⟩
  have om := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZD) hw
  obtain ⟨β,card,eq⟩ := ZFC.cardinal_rep_l ID (preserves_zfc_l o C g) Y
  obtain ⟨α,_,rfl⟩ := every_ordinal_old Z o g e ground card.1
  obtain ⟨b,bij⟩ := eq.symm ZD ID
  obtain ⟨p',fp',old⟩ := orig.conjugate ZD om fr bij
  obtain ⟨X,p,fp,tag⟩ := exists_tagged_prefix Z hw α
  have ep := (fe_fn_image_l Z.1 ZD.1 e.map e.inj e.full _ _ _).mp fp
  have moved := old.tagged ZD om labels fp' ep (tag.image Z ZD e hw)
  obtain ⟨Q,lq⟩ := labels_exists_of_isOmega Z hw
  exact ⟨X,p,Q,fp,lq,moved.relabel ZD labels (lq.image_full Z ZD e hw)⟩

include o g ground in
/-- Construct a ground-generated presentation at a prescribed degree κ,
using a single representation in the extension at a larger test set. -/
theorem grounded_of_represents (hw : M.IsOmega w) {R A : D.Domain} {κ B T L : M.Domain}
    (ok : M.IsOrdinal κ) (small : M.mem B κ) (size : M.CardinalLessOrEqual I P B)
    (pow : M.IsPowerSetOf T P) (kl : M.MemberSubset κ L) (tl : M.MemberSubset T L)
    (rep : Represents (M := D) (e.map w) R A (e.map L)) :
    GroundedRepresentation e w κ R A := by
  obtain ⟨X,p,Q,fp,lq,S,F,ff,good,proj,test⟩ :=
    checked_support_of_represents C o g e ground hw rep
  let Idx := {n : M.Domain // M.mem n w}
  have get (n : Idx) := ff.2.1 (e.map n.val) (e.mem.mpr n.property)
  let ν : Idx → D.Domain := fun n => Classical.choose (get n)
  have row (n : Idx) : Rd_entry_d (M := D) (e.map n.val) (ν n) F :=
    (Classical.choose_spec (get n)).2
  have recover (n : Idx) : ∃ μ,
      (FilterZF.Maximal_d (ℳ := M) X μ ∧ Ed_complete_d κ X μ) ∧
        GroundGenerated e X μ (ν n) := by
    obtain ⟨u,c⟩ := good _ _ (row n)
    exact ground_generated_of_complete C o g e ground ok small size pow u
      (c.restrict ZD (mapped_sub e kl) u.1.2.1) (c.restrict ZD (mapped_sub e tl) u.1.2.1)
  exact ⟨X,Q,p,S,F,fun n => Classical.choose (recover n),ν,lq,fp,ff,row,
    fun n => (Classical.choose_spec (recover n)).1,
    fun n => (Classical.choose_spec (recover n)).2,
    fun x hx n m => proj x hx _ _ _ _ (row n) (row m),test⟩

include o g ground in
/-- No ground coding is required of the input representations. -/
theorem cofinalGrounded_of_represents (hw : M.IsOmega w) {R : D.Domain}
    (supply : ∀ A, D.MemberSubset A R → UniversalBaire (M := D) (e.map w) R A →
      ∀ L, Represents (M := D) (e.map w) R A (e.map L))
    (floor : M.Domain) (ofloor : M.IsOrdinal floor) :
    CofinalGrounded e w floor R := by
  intro A sub ub α oa
  obtain ⟨B,card,_,bij⟩ := ZFC.cardinal_rep_l I C P
  obtain ⟨i,rev⟩ := ZF.exists_inverseBijection Z I bij
  obtain ⟨β,ob',fb,ab⟩ := above_two C ofloor oa
  obtain ⟨κ,ok,bk,sk⟩ := above_two C ob' card.1
  obtain ⟨T,pow⟩ := ZF.exists_powerSet Z P
  obtainₛ L,union := ⟪κ ∪ T⟫
  exact ⟨κ,ok.transitive β bk floor fb,ok.transitive β bk α ab,
    grounded_of_represents C o g e ground hw ok sk ⟨i,rev.1⟩ pow
      (fun t ht => (union t).mpr (.inl ht)) (fun t ht => (union t).mpr (.inr ht))
      (supply A sub ub L)⟩

include o g ground in
/-- Specialize transport to the identity comparison. It gives arbitrary
internal bounds, including new sets not themselves checked names. -/
theorem represents_of_cofinalGrounded (hw : M.IsOmega w) {R : D.Domain}
    (supply : ∀ floor, M.IsOrdinal floor → CofinalGrounded e w floor R)
    {A : D.Domain} (sub : D.MemberSubset A R)
    (ub : UniversalBaire (M := D) (e.map w) R A) (L : D.Domain) :
    Represents (M := D) (e.map w) R A L := by
  obtain ⟨B,card,i,bij⟩ := ZFC.cardinal_rep_l I C P
  obtain ⟨j,rev⟩ := ZF.exists_inverseBijection Z I bij
  have size : M.CardinalLessOrEqual I P B := ⟨j,rev.1⟩
  obtain ⟨β,hβ,_,b⟩ := ZFC.cardinal_rep_l ID (preserves_zfc_l o C g) L
  obtain ⟨α,oa,rfl⟩ := every_ordinal_old Z o g e ground hβ.1
  obtain ⟨κ,bk,ak,rep⟩ := supply B card.1 A sub ub α oa
  obtain ⟨T,_,same,all⟩ := transfer_grounded_representation C o g o g e e ground ground
    ZD (FullMap.identity D) (FullMap.identity D) (fun _ => rfl) (fun _ _ => Iff.rfl)
    hw (RB := R) rfl size size bk sub rep
  change A = T at same
  subst T
  obtain ⟨k,inv⟩ := ZF.exists_inverseBijection ZD ID b
  exact all L ⟨α,ak,k,inv.1⟩

include o g ground in
/-- Exact production criterion in any set-generic extension. -/
theorem cofinalGrounded_iff_represents (hw : M.IsOmega w) (R : D.Domain) :
    (∀ floor, M.IsOrdinal floor → CofinalGrounded e w floor R) ↔
      ∀ A, D.MemberSubset A R → UniversalBaire (M := D) (e.map w) R A →
        ∀ L, Represents (M := D) (e.map w) R A L := by
  exact ⟨fun h _ sub ub => represents_of_cofinalGrounded C o g e ground hw h sub ub,
    fun h => cofinalGrounded_of_represents C o g e ground hw
      (fun A sub ub L => h A sub ub (e.map L))⟩

/-- The two presentations agree for unbounded degrees. To cover a test L
take a degree strictly above the internal cardinal of L and ω. -/
theorem represents_iff_word_homogeneous {R A : M.Domain} (real : Baire_d I w R) :
    (∀ L, Represents (M := M) w R A L) ↔
      ∀ α, M.IsOrdinal α → ∃ κ, M.IsOrdinal κ ∧ M.mem α κ ∧ M.mem w κ ∧
        Word.Homogeneous (M := M) w R A κ := by
  constructor
  · intro h α oa
    obtain ⟨κ,ok,ak,wk⟩ := above_two C oa (real.1.isOrdinal (ZF.modelsKP Z))
    exact ⟨κ,ok,ak,wk,Word.of_represents C real ok wk (h κ)⟩
  · intro h L
    obtain ⟨α,card,_,bij⟩ := ZFC.cardinal_rep_l I C L
    obtain ⟨i,inv⟩ := ZF.exists_inverseBijection Z I bij
    obtain ⟨κ,_,ak,wk,hom⟩ := h α card.1
    exact hom.represents C real wk
      (fun _ _ u cm => completeOn_of_ed_complete Z ak inv.1 u cm)

include o g in
/-- Soundness in either extension follows from ground countability. -/
theorem extension_sound_of_countable (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    {R : D.Domain} (real : Baire_d ID (e.map w) R) : Sound (M := D) (e.map w) R := by
  obtain ⟨f,onto⟩ := count
  exact sound_of_countable_base_hit (preserves_zfc_l o C g)
    (extension_countable_l (B := P) (R := U) (z := P) (G := G) Z f onto) real

include o g ground in
/-- Exact remaining mathematical obligation for either extension of a
countable ground. The right side only refers to the internal trees and
finite powers in that extension. -/
theorem grounded_sound_iff_tree_homogeneity (hw : M.IsOmega w)
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    {R : D.Domain} (real : Baire_d ID (e.map w) R) :
    (∀ floor, M.IsOrdinal floor → CofinalGrounded e w floor R ∧ Sound (M := D) (e.map w) R) ↔
      ∀ A, D.MemberSubset A R → TreeBaire ZD (e.map w) R A →
        ∀ α, D.IsOrdinal α → ∃ κ, D.IsOrdinal κ ∧ D.mem α κ ∧ D.mem (e.map w) κ ∧
          Word.Homogeneous (M := D) (e.map w) R A κ := by
  let CD := preserves_zfc_l o C g
  have prod := cofinalGrounded_iff_represents C o g e ground hw R
  constructor
  · intro h A sub tree
    exact (represents_iff_word_homogeneous CD real).mp
      (prod.mp (fun f hf => (h f hf).1) A sub ((theorem32_exact CD real sub).mpr tree))
  · intro h
    have cg := prod.mpr fun A sub ub => (represents_iff_word_homogeneous CD real).mpr
      (h A sub ((theorem32_exact CD real sub).mp ub))
    exact fun f hf => ⟨cg f hf,extension_sound_of_countable C o g e count real⟩

include o g ground in
/-- Unboundedly many normal measures in the actual extension come from
ground measures. Choose the ground measurable above the size of the
forcing and above the given ordinal of the extension. -/
theorem cofinal_normal_lifts (hw : M.IsOmega w) (pc : Wd_proper_d I)
    {α : D.Domain} (oa : D.IsOrdinal α) :
    ∃ κ μ ν, Measurable_d I κ ∧ Measurable_d ID (e.map κ) ∧ D.mem α (e.map κ) ∧
      D.mem (e.map w) (e.map κ) ∧ Nm_measure_d κ μ ∧ Nm_measure_d (e.map κ) ν ∧
      GroundGenerated e κ μ ν := by
  obtain ⟨β,ob,rfl⟩ := every_ordinal_old Z o g e ground oa
  obtain ⟨B,card,_,bij⟩ := ZFC.cardinal_rep_l I C P
  obtain ⟨i,rev⟩ := ZF.exists_inverseBijection Z I bij
  obtain ⟨γ,og,bg,sg⟩ := above_two C ob card.1
  obtain ⟨κ,gk,meas⟩ := woodin_proper_measurables_l I Z pc γ og
  have tr := meas.1.1.transitive.memberSubset gk
  obtain ⟨me,μ,ν,um,un,basis,_⟩ := cr_small_measure_l C hw o (tr B sg) ⟨i,rev.1⟩
    meas g e.map e.inj e.full ground
  obtain ⟨w',_,hw',wk,_⟩ := meas.2
  have eq := hw'.eq_l Z.1 hw
  subst w'
  exact ⟨κ,μ,ν,meas,me,e.mem.mpr (tr β bg),e.mem.mpr wk,um,un,un.ultra,basis⟩

include o g ground in
/-- It suffices to test at measurable cardinals. The predicates
on the right refer to the extension alone. -/
theorem grounded_sound_iff_measurable_homogeneity (hw : M.IsOmega w) (pc : Wd_proper_d I)
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    {R : D.Domain} (real : Baire_d ID (e.map w) R) :
    (∀ floor, M.IsOrdinal floor → CofinalGrounded e w floor R ∧ Sound (M := D) (e.map w) R) ↔
      ∀ A, D.MemberSubset A R → TreeBaire ZD (e.map w) R A →
        ∀ κ, Measurable_d ID κ → Word.Homogeneous (M := D) (e.map w) R A κ := by
  constructor
  · intro h A sub tree κ meas
    let CD := preserves_zfc_l o C g
    obtain ⟨u,_,hu,uk,_⟩ := meas.2
    have eq := hu.eq_l ZD.1 real.1
    subst u
    exact Word.of_represents CD real meas.1.1 uk
      (represents_of_cofinalGrounded C o g e ground hw (fun f hf => (h f hf).1) sub
        ((theorem32_exact CD real sub).mpr tree) κ)
  · intro h
    apply (grounded_sound_iff_tree_homogeneity C o g e ground hw count real).mpr
    intro A sub tree α oa
    obtain ⟨κ,_,_,_,me,ak,wk,_⟩ := cofinal_normal_lifts C o g e ground hw pc oa
    exact ⟨e.map κ,me.1.1,ak,wk,h A sub tree _ me⟩

end UltimateL.Sealing.Measure
