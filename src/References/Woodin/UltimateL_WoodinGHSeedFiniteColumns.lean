import UltimateL_WoodinGHAnchorRootColumn

import UltimateL_WoodinGHVoteDirectedRoot
import UltimateL_WoodinGHVoteLowRetract
/-! A seed adds four distinguished values to a transitive backbone which
already contains all real values: A, R, their unordered pair, and its
transitive closure. The finite cross-edges can be added inside the
pointclass when the generator A itself is presented. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ)

include Z real ad dc th in
theorem gh_pc_fin_exists {n : Nat} {q : Fin n → M.Domain → Prop}
    (each : ∀ i, GhPointclass Z w R θ (q i)) :
    GhPointclass Z w R θ (fun x => ∃ i, q i x) := by
  induction n with
  | zero =>
    apply gh_pc_congr Z (gh_pc_not Z real ad dc th (gh_pc_unconditional_top Z real ad dc th))
    exact fun _ _ => ⟨fun no => (no trivial).elim,fun ⟨i,_⟩ => i.elim0⟩
  | succ n ih =>
    apply gh_pc_congr Z (gh_pc_or Z real ad dc th (each 0) (ih (fun i => each i.succ)))
    intro x _
    constructor
    · rintro (at0|⟨i,h⟩)
      · exact ⟨0,at0⟩
      · exact ⟨i.succ,h⟩
    · rintro ⟨i,h⟩
      exact Fin.cases (fun h' => .inl h') (fun i h' => .inr ⟨i,h'⟩) i h

include Z in
/-- No new predecessors other than the four displayed seed values are
needed to adjoin the seed to the transitive common real-name carrier. -/
theorem gh_seed_fin_extension {A S U : M.Domain} (ar : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (tr : M.TransitiveSet U) (ru : M.MemberSubset R U) :
    ∃ p, Pair_d M p A R ∧ M.mem p S ∧ M.mem A S ∧ M.mem R S ∧
      (∀ z, M.mem z S → M.mem z U ∨ z = A ∨ z = R ∨ z = p) ∧
      ∃ V, M.TransitiveSet V ∧
        (∀ z, M.mem z V ↔ M.mem z U ∨ ∃ i : Fin 4, z = [A,R,p,S].get i) := by
  obtain ⟨p,pr,tc⟩ := seed
  obtainₛ D,d := ⟪U ∪ p⟫
  obtainₛ P,s := ⟪{p,p}⟫
  obtainₛ W,wrd := ⟪D ∪ P⟫
  have showW z : M.mem z W ↔ M.mem z U ∨ z = A ∨ z = R ∨ z = p := by
    rw [wrd,d,pr,s]
    exact ⟨fun h => h.elim (fun j => j.elim Or.inl (fun r => .inr (r.elim Or.inl (fun t => .inr (.inl t)))))
      (fun j => .inr (.inr (.inr (j.elim id id)))),
      fun h => h.elim (fun z => .inl (.inl z)) fun j =>
        j.elim (fun z => .inl (.inr (.inl z))) (fun r =>
          r.elim (fun z => .inl (.inr (.inr z))) (fun z => .inr (.inl z)))⟩
  have trW : M.TransitiveSet W := by
    intro a aw b ba
    apply (showW b).mpr
    rcases (showW a).mp aw with aU|rfl|rfl|rfl
    · exact .inl (tr a aU b ba)
    · exact .inl (ru b (ar b ba))
    · exact .inl (ru b ba)
    · exact .inr (((pr b).mp ba).elim Or.inl (fun r => .inr (.inl r)))
  have ss := tc.2.2 W trW ((showW p).mpr (.inr (.inr (.inr rfl))))
  obtainₛ S0,t := ⟪{S,S}⟫
  obtainₛ V,v := ⟪W ∪ S0⟫
  refine ⟨p,pr,tc.2.1,tc.1 p tc.2.1 A ((pr A).mpr (.inl rfl)),
    tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)),fun z zs => (showW z).mp (ss z zs),V,?_,?_⟩
  · intro a av b ba
    rcases (v a).mp av with aw|a0
    · exact (v b).mpr (.inl (trW a aw b ba))
    · obtain rfl := ((t a).mp a0).elim id id
      exact (v b).mpr (.inl (ss b ba))
  · intro z
    refine (v z).trans ⟨?_,?_⟩
    · rintro (zw|z0)
      · rcases (showW z).mp zw with zu|za|zr|zp
        · exact .inl zu
        · exact .inr ⟨0,za⟩
        · exact .inr ⟨1,zr⟩
        · exact .inr ⟨2,zp⟩
      · exact .inr ⟨3,((t z).mp z0).elim id id⟩
    · rintro (zu|⟨i,zi⟩)
      · exact .inl ((showW z).mpr (.inl zu))
      refine Fin.cases (fun h => .inl ((showW z).mpr (.inr (.inl h))))
        (Fin.cases (fun h => .inl ((showW z).mpr (.inr (.inr (.inl h)))))
          (Fin.cases (fun h => .inl ((showW z).mpr (.inr (.inr (.inr h)))))
            (Fin.cases (fun h => .inr ((t z).mpr (.inl h))) (fun i => i.elim0)))) i zi

/-- The exact finite extension edge predicate, by four distinguished target
names and any existing base names. Edges among the new names are discrete. -/
def GhSeedAddedEdge {M : Structure.{0}} (w R f g : M.Domain) (t : M.Domain → M.Domain)
    (q vals : Fin 4 → M.Domain) (a b : M.Domain) : Prop :=
  ∃ i, b = q i ∧ (GhAnchorInside (M := M) w R f g t (vals i) a ∨
    ∃ j, a = q j ∧ M.mem (vals j) (vals i))

include Z real ad dc th in
set_option maxHeartbeats 1700000 in
theorem gh_presented_seed_finite_columns {f g C A S B : M.Domain}
    (idx : Kc_index_d J w f g) {t : M.Domain → M.Domain}
    (lab : GhLabels (M := M) w C t) (seed : Seed (M := M) A R S)
    (pre : GhPresented Z w R θ A) (base : GhPresented Z w R θ B)
    (q : Fin 4 → M.Domain) :
    ∃ p X, Pair_d M p A R ∧ GhPresented Z w R θ X ∧ M.MemberSubset B X ∧
      (∀ c, M.mem c X → M.mem c B ∨
        ∃ a, M.mem a R ∧ ∃ b, M.mem b R ∧ GhCodePair w f g a b c ∧
          GhSeedAddedEdge (M := M) w R f g t q (fun i => [A,R,p,S].get i) a b) ∧
      ∀ a b c, M.mem a R → M.mem b R → GhCodePair w f g a b c →
        (M.mem c X ↔ M.mem c B ∨ GhSeedAddedEdge (M := M) w R f g t q (fun i => [A,R,p,S].get i) a b) := by
  obtain ⟨p,pr,tc⟩ := seed
  let vals : Fin 4 → M.Domain := fun i => [A,R,p,S].get i
  let h a b := GhSeedAddedEdge (M := M) w R f g t q vals a b
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have empty := gh_pc_not Z real ad dc th top
  have allS : M.MemberSubset R S := tc.1 R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)))
  have pp : GhPointclass Z w R θ (fun x => M.mem x p) :=
    gh_pc_congr Z (gh_pc_or Z real ad dc th (gh_pc_const Z real ad dc th top
      (gh_real_id Z real) A) (gh_pc_const Z real ad dc th top (gh_real_id Z real) R))
      (fun x _ => (pr x).symm)
  have vp (i : Fin 4) : GhPointclass Z w R θ (fun x => M.mem x (vals i)) := by
    refine Fin.cases ⟨A,pre,fun _ _ => Iff.rfl⟩
      (Fin.cases (gh_pc_congr Z top (fun x xf => iff_of_true trivial
        ((real.2 x).mpr (fn0_function_l K xf))))
        (Fin.cases pp (Fin.cases (gh_pc_congr Z top (fun x xf => iff_of_true trivial
          (allS x ((real.2 x).mpr (fn0_function_l K xf))))) (fun i => i.elim0)))) i
  have pc : GhBinaryTest Z w R θ h := by
    intro a b na nb
    apply gh_pc_fin_exists Z real ad dc th
    intro i
    apply gh_pc_and Z real ad dc th (gh_pc_const Z real ad dc th top nb (q i))
    apply gh_pc_or Z real ad dc th (gh_anchor_inside_presented_pc Z real ad dc th idx lab (vp i) na)
    apply gh_pc_fin_exists Z real ad dc th
    intro j
    by_cases hit : M.mem (vals j) (vals i)
    · exact gh_pc_congr Z (gh_pc_const Z real ad dc th top na (q j)) (fun _ _ =>
        ⟨fun val => ⟨val,hit⟩,And.left⟩)
    · exact gh_pc_congr Z empty (fun _ _ => iff_of_false (fun f => f trivial) (fun f => hit f.2))
  obtain ⟨X,prX,law⟩ := gh_pc_or Z real ad dc th (h := fun c => M.mem c B)
    ⟨B,base,fun _ _ => Iff.rfl⟩ (gh_pc_paired_image Z real ad dc th co top pc f g)
  have dom {D} (p : GhPresented Z w R θ D) : M.MemberSubset D R := by
    obtain ⟨_,_,_,_,_,_,rd⟩ := p
    exact fun u ud => ((rd u).mp ud).1
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  refine ⟨p,X,pr,prX,fun c cb => (law c (rf c (dom base c cb))).mpr (.inl cb),?_,?_⟩
  · exact fun c cx => (law c (rf c (dom prX c cx))).mp cx
  · intro a b c ar br pair
    refine (law c pair.1).trans ⟨?_,?_⟩
    · rintro (cb|⟨a',ar',b',br',p',ab⟩)
      · exact .inl cb
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf a' ar') (rf b' br') pair p'
      exact .inr ab
    · rintro (cb|ab)
      · exact .inl cb
      · exact .inr ⟨a,ar,b,br,pair,ab⟩


set_option maxHeartbeats 2200000 in
include Z real ad dc th in
/-- If the source really dedicates only the specified labels to the
finite seed extension, the constructed presented code protects that
whole frame in a monotone vote. The condition is on the source naming,
not on formulas or witness choice in the slices. -/
theorem gh_presented_protected_seed_extension {f g C A p S B R0 E L U P T F H : M.Domain}
    (idx : Kc_index_d J w f g) {t : M.Domain → M.Domain}
    (lab : GhLabels (M := M) w C t) (ar : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (pair : Pair_d M p A R)
    (pre : GhPresented Z w R θ A) (base : GhPresented Z w R θ B)
    (source : Wc_map_d R P T F) (common : Wc_map_d L R0 U H)
    (lr : M.MemberSubset L R) (ru : M.MemberSubset R U)
    (sourceRead : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (baseRead : ∀ a b, Rd_entry_d a b R0 ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c B)
    (baseSub : M.MemberSubset B E)
    (sourceEdge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b P ↔ M.mem x y))
    (baseEdge : ∀ a b x y, Rd_entry_d a x H → Rd_entry_d b y H →
      (Rd_entry_d a b R0 ↔ M.mem x y))
    (up : ∀ a v, Rd_entry_d a v H → Rd_entry_d a v F)
    (exclusive : ∀ a v, Rd_entry_d a v F → M.mem v U → M.mem a L)
    (q : Fin 4 → M.Domain) (qr : ∀ i, M.mem (q i) R)
    (named : ∀ i, Rd_entry_d (q i) ([A,R,p,S].get i) F)
    (newExclusive : ∀ a i, Rd_entry_d a ([A,R,p,S].get i) F →
      M.mem a L ∨ ∃ j, a = q j)
    (oldRead : ∀ i a, GhAnchorInside (M := M) w R f g t ([A,R,p,S].get i) a ↔
      ∃ v, M.mem v ([A,R,p,S].get i) ∧ Rd_entry_d a v H) :
    ∃ D, GhPresented Z w R θ D ∧ M.MemberSubset B D ∧ M.MemberSubset D E ∧
      ∀ Y, M.MemberSubset D Y → M.MemberSubset Y E → ∃ Q V G, Wc_map_d R Q V G ∧
        (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
          ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) ∧
        (∀ i, Rd_entry_d (q i) ([A,R,p,S].get i) G) := by
  let vals : Fin 4 → M.Domain := fun i => [A,R,p,S].get i
  obtain ⟨p',p'pair,_,_,_,_,V₀,vt,val⟩ := gh_seed_fin_extension Z ar seed common.transitive ru
  have heq : p' = p := Z.1.eq_of_same_members p' p (fun v => (p'pair v).trans (pair v).symm)
  subst p'
  obtain ⟨p',D,p'pair,dp,bd,shape,dread⟩ := gh_presented_seed_finite_columns Z real ad dc th
    idx lab seed pre base q
  have heq : p' = p := Z.1.eq_of_same_members p' p (fun v => (p'pair v).trans (pair v).symm)
  subst p'
  let qa := q 0
  let qr' := q 1
  let qp := q 2
  let qs := q 3
  obtainₛ U₁,u₁ := ⟪{qa,qr'}⟫
  obtainₛ U₂,u₂ := ⟪{qp,qs}⟫
  obtainₛ L₁,ll₁ := ⟪L ∪ U₁⟫
  obtainₛ L₂,ll₂ := ⟪L₁ ∪ U₂⟫
  have domain a : M.mem a L₂ ↔ M.mem a L ∨ ∃ i, a = q i := by
    rw [ll₂,ll₁,u₁,u₂]
    constructor
    · rintro ((al|a₀|a₁)|a₂|a₃)
      · exact .inl al
      · exact .inr ⟨0,a₀⟩
      · exact .inr ⟨1,a₁⟩
      · exact .inr ⟨2,a₂⟩
      · exact .inr ⟨3,a₃⟩
    · rintro (al|⟨i,h⟩)
      · exact .inl (.inl al)
      refine Fin.cases (fun e => .inl (.inr (.inl e)))
        (Fin.cases (fun e => .inl (.inr (.inr e)))
          (Fin.cases (fun e => .inr (.inl e))
            (Fin.cases (fun e => .inr (.inr e)) (fun j => j.elim0)))) i h
  have sub : M.MemberSubset L₂ R := by
    intro a al
    rcases (domain a).mp al with h|⟨i,rfl⟩
    · exact lr a h
    · exact qr i
  have preimage a x (ax : Rd_entry_d a x F) : M.mem a L₂ ↔ M.mem x V₀ := by
    constructor
    · intro al
      rcases (domain a).mp al with al|⟨i,rfl⟩
      · obtain ⟨y,yu,ay⟩ := common.function.2.1 a al
        exact (val x).mpr (.inl ((fn0_function_l K source.function).1.2 a y x (up a y ay) ax ▸ yu))
      · have eq := (fn0_function_l K source.function).1.2 (q i) (vals i) x (named i) ax
        exact (val x).mpr (.inr ⟨i,eq.symm⟩)
    · intro xv
      rcases (val x).mp xv with xu|⟨i,rfl⟩
      · exact (domain a).mpr (.inl (exclusive a x ax xu))
      · exact (domain a).mpr (newExclusive a i ax)
  have closed a b (ar' : M.mem a R) (bl : M.mem b L₂) (ab : Rd_entry_d a b P) :
      M.mem a L₂ := by
    obtain ⟨x,_,ax⟩ := source.function.2.1 a ar'
    obtain ⟨y,_,by'⟩ := source.function.2.1 b (sub b bl)
    exact (preimage a x ax).mpr (vt y ((preimage b y by').mp bl) x ((sourceEdge a b x y ax by').mp ab))
  have ds : M.MemberSubset D E := by
    intro c cd
    rcases shape c cd with cb|⟨a,ar',b,br,p',i,rfl,old|⟨j,rfl,mem⟩⟩
    · exact baseSub c cb
    · obtain ⟨v,vi,av⟩ := (oldRead i a).mp old
      exact (gh_native_pair_truth Z real idx ar' (qr i) p' sourceRead).mp
        ((sourceEdge a (q i) v (vals i) (up a v av) (named i)).mpr vi)
    · exact (gh_native_pair_truth Z real idx (qr j) (qr i) p' sourceRead).mp
        ((sourceEdge (q j) (q i) (vals j) (vals i) (named j) (named i)).mpr mem)
  have kept a b (al : M.mem a L₂) (bl : M.mem b L₂) (ab : Rd_entry_d a b P) :
      ∃ c, GhCodePair w f g a b c ∧ M.mem c D := by
    obtain ⟨ar',br,c,p',_⟩ := (sourceRead a b).mp ab
    refine ⟨c,p', (dread a b c ar' br p').mpr ?_⟩
    obtain ⟨x,_,ax⟩ := source.function.2.1 a ar'
    rcases (domain b).mp bl with bold|⟨i,rfl⟩
    · obtain ⟨y,yU,by'⟩ := common.function.2.1 b bold
      have xy := (sourceEdge a b x y ax (up b y by')).mp ab
      have aold := exclusive a x ax (common.transitive y yU x xy)
      obtain ⟨x',_,ax'⟩ := common.function.2.1 a aold
      have eq := (fn0_function_l K source.function).1.2 a x' x (up a x' ax') ax
      exact .inl ((gh_native_pair_truth Z real idx ar' br p' baseRead).mp
        ((baseEdge a b x' y ax' by').mpr (eq.symm ▸ xy)))
    · have xy := (sourceEdge a (q i) x (vals i) ax (named i)).mp ab
      refine .inr ⟨i,rfl,?_⟩
      rcases (domain a).mp al with aold|⟨j,rfl⟩
      · obtain ⟨x',_,ax'⟩ := common.function.2.1 a aold
        have eq := (fn0_function_l K source.function).1.2 a x' x (up a x' ax') ax
        exact .inl ((oldRead i a).mpr ⟨x',eq.symm ▸ xy,ax'⟩)
      · have eq := (fn0_function_l K source.function).1.2 (q j) (vals j) x (named j) ax
        exact .inr ⟨j,rfl,(show M.mem (vals j) (vals i) from by rw [eq]; exact xy)⟩
  refine ⟨D,dp,bd,ds,?_⟩
  intro Y dy ye
  obtain ⟨Q,V,G,qwf,qread,keep⟩ := gh_collapse_of_mono_slice Z source sourceRead sub closed kept dy ye
  exact ⟨Q,V,G,qwf,qread,fun i => (keep (q i) (vals i) ((domain (q i)).mpr (.inr ⟨i,rfl⟩))).mp (named i)⟩

#print axioms gh_seed_fin_extension
#print axioms gh_presented_seed_finite_columns
#print axioms gh_presented_protected_seed_extension
end UltimateL.Intro.RankMarker
