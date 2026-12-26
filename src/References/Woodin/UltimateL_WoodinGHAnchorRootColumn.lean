import UltimateL_WoodinGHAnchorRelative
/-! Restrict the presented common code to an arbitrary internal collection
Y that contains the reals. Y need not be ordinal definable. On the only
nontrivial tag, membership in Y is a discrete test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g C E Y : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

include real ad dc th idx in
theorem gh_anchor_inside_presented_pc {t α : M.Domain → M.Domain} (lab : GhLabels (M := M) w C t)
    (pre : GhPointclass Z w R θ (fun a => M.mem a Y)) (na : GhRealName (M := M) w α) :
    GhPointclass Z w R θ (fun x => GhAnchorInside (M := M) w R f g t Y (α x)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have any {g' : M.Domain → M.Domain} (nm : GhRealName (M := M) w g') (i : Bool) :
      GhPointclass Z w R θ (fun x => M.mem (ghAnchorVal (M := M) t i (g' x)) Y) := by
    cases i with
    | false =>
      exact gh_pc_subst Z real ad dc th nm pre
    | true =>
      obtain ⟨G,_,rad⟩ := (gh_name_comp Z real lab.1 nm).1
      obtainₛ A,test := ⟪x ∈ R | ∃ v ∈ Y, rd_entry0_sat_l(x,v,G)⟫
      refine gh_pc_closed Z real ad dc th top (A := A) ?_ ?_
      · intro x xf
        refine (test x).trans ⟨?_,fun hit => ⟨(real.2 _).mpr (fn0_function_l K xf),
          t (g' x),hit,(rad x xf _).mpr rfl⟩⟩
        rintro ⟨_,a,ay,read⟩
        change M.mem ((t ∘ g') x) Y
        exact (rad x xf a).mp read ▸ ay
      · intro x xf lim
        obtain ⟨m,mw,fix⟩ := lab.2.1 (g' x) (nm.2.2 x xf)
        obtain ⟨n,nw,cont⟩ := gh_name_continuous Z real nm xf m mw
        obtain ⟨y,yf,near,hit⟩ := lim n nw
        change M.mem (t (g' x)) Y
        exact (fix _ (nm.2.2 y yf) (cont y yf near)).symm ▸ hit
  have tag (i : Bool) : M.mem (ghAnchorTag (M := M) f g i) R := by
    cases i with
    | false => exact (real.2 f).mpr (fn0_function_l K idx.fst)
    | true => exact (real.2 g).mpr (fn0_function_l K idx.snd)
  let step (i : Bool) x := ∃ u, M.mem u R ∧ GhCodePair w f g u (ghAnchorTag (M := M) f g i) (α x) ∧
      M.mem (ghAnchorVal (M := M) t i u) Y
  have pass (i : Bool) : GhPointclass Z w R θ (step i) := by
    refine gh_pc_ex Z real ad dc th co (body := fun x u => GhCodePair w f g u (ghAnchorTag (M := M) f g i) (α x) ∧
      M.mem (ghAnchorVal (M := M) t i u) Y) ?_
    exact gh_pc_and Z real ad dc th
      (gh_pc_name_tag Z real ad dc th co top co.2.1 (gh_real_comp Z real na co.1) f g _ (tag i)) (any co.2.1 i)
  apply gh_pc_congr Z (gh_pc_or Z real ad dc th (pass false) (pass true))
  intro x _
  constructor
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨i,h⟩
    cases i with
    | false => exact Or.inl h
    | true => exact Or.inr h


/- Add a fixed target with an entire presented column of incoming edges.
The input row of reals A can be all Baire reals, or any presented candidate
generator. Finite unions with other such columns preserve presentation. -/
include real ad dc th idx in
theorem gh_presented_anchor_column {t : M.Domain → M.Domain} {A q B : M.Domain}
    (lab : GhLabels (M := M) w C t) (pre : GhPointclass Z w R θ (fun a => M.mem a A))
    (base : GhPresented Z w R θ B) :
    ∃ X, GhPresented Z w R θ X ∧ M.MemberSubset B X ∧ (∀ c, M.mem c X → M.mem c B ∨
      ∃ a, M.mem a R ∧ GhCodePair w f g a q c ∧ GhAnchorInside (M := M) w R f g t A a) ∧
      ∀ a b c, M.mem a R → M.mem b R → GhCodePair w f g a b c →
        (M.mem c X ↔ M.mem c B ∨ GhAnchorInside (M := M) w R f g t A a ∧ b = q) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have binary : GhBinaryTest Z w R θ (fun a b => GhAnchorInside (M := M) w R f g t A a ∧ b = q) := by
    intro u v nu nv
    exact gh_pc_and Z real ad dc th (gh_anchor_inside_presented_pc Z real ad dc th idx lab pre nu)
      (gh_pc_const Z real ad dc th top nv q)
  obtain ⟨X,pr,law⟩ := gh_pc_or Z real ad dc th (h := fun c => M.mem c B)
    ⟨B,base,fun _ _ => Iff.rfl⟩ (gh_pc_paired_image Z real ad dc th co top (Q := fun a b => GhAnchorInside (M := M) w R f g t A a ∧ b = q) binary f g)
  have dom {D} (p : GhPresented Z w R θ D) : M.MemberSubset D R := by
    obtain ⟨_,_,_,_,_,_,rd⟩ := p
    exact fun u ud => ((rd u).mp ud).1
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  refine ⟨X,pr,fun c cb => (law c (rf _ (dom base c cb))).mpr (.inl cb),?_,?_⟩
  · intro c cx
    rcases (law c (rf _ (dom pr _ cx))).mp cx with h|⟨a,ar,b,_,pair,inside,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨a,ar,pair,inside⟩
  · intro a b c ar br pair
    refine (law c pair.1).trans (or_congr_right ⟨?_,?_⟩)
    · rintro ⟨u,ur,v,vr,uv,inU,vq⟩
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf u ur) (rf v vr) pair uv
      exact ⟨inU,vq⟩
    · rintro ⟨inA,bq⟩
      exact ⟨a,ar,b,br,pair,inA,bq⟩


/-- Exact full incoming column, not just those tested at literal real names.
Choose any name for a presented set of reals D in the actual ambient graph. -/
theorem gh_protect_actual_setofreals_column {w R θ f g C L F T V H E P D B q : M.Domain}
    {t : M.Domain → M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)
    (lab : GhLabels (M := M) w C t) (pre : GhPointclass Z w R θ (fun a => M.mem a D))
    (sub : M.MemberSubset D R) (rt : M.MemberSubset R T)
    (inside : ∀ a, GhAnchorInside (M := M) w R f g t D a ↔ ∃ x, M.mem x D ∧ Rd_entry_d a x H)
    (hf : Fn0_d L T H) (ff : M.IsSetFunctionFromTo J F R V)
    (up : ∀ a x, Rd_entry_d a x H → Rd_entry_d a x F)
    (only : ∀ a x, Rd_entry_d a x F → M.mem x T → M.mem a L)
    (qv : Rd_entry_d q D F)
    (seedB : GhPresented Z w R θ B) (be : M.MemberSubset B E)
    (ed : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem x y))
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E) :
    ∃ X, GhPresented Z w R θ X ∧ M.MemberSubset B X ∧ M.MemberSubset X E ∧
      ∀ Y, M.MemberSubset X Y → M.MemberSubset Y E → ∀ a c, M.mem a R → GhCodePair w f g a q c →
        (M.mem c Y ↔ Rd_entry_d a q P) := by
  obtain ⟨X,p,bx,shape,test⟩ := gh_presented_anchor_column Z real ad dc th idx (q := q) lab pre seedB
  have qr := ff.input_mem_of_pairMember qv
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have decode a b c (ar : M.mem a R) (br : M.mem b R) (pair : GhCodePair w f g a b c) :
      Rd_entry_d a b P ↔ M.mem c E := by
    refine ⟨?_,fun ce => (read a b).mpr ⟨ar,br,c,pair,ce⟩⟩
    intro ab
    obtain ⟨_,_,c',p',ce⟩ := (read a b).mp ab
    exact gh_pair_unique Z idx (rf a ar) (rf b br) p' pair ▸ ce
  have iffPred a (ar : M.mem a R) :
      GhAnchorInside (M := M) w R f g t D a ↔ Rd_entry_d a q P := by
    rw [inside]
    refine ⟨fun ⟨x,xd,ax⟩ => (ed a q x D (up a x ax) qv).mpr xd,?_⟩
    intro aq
    obtain ⟨x,_,ax⟩ := ff.2.2 a ar
    have xd := (ed a q x D ax qv).mp aq
    obtain ⟨u,_,au⟩ := hf.2.1 a (only a x ax (rt _ (sub _ xd)))
    exact ⟨x,xd,(ff.1.2 a u x (up a u au) ax) ▸ au⟩
  refine ⟨X,p,bx,?_,?_⟩
  · intro c cx
    rcases shape c cx with cb|⟨a,ar,pair,inA⟩
    · exact be c cb
    · exact (decode a q c ar qr pair).mp ((iffPred a ar).mp inA)
  · intro Y xy ye a c ar pair
    exact ⟨fun cy => (decode a q c ar qr pair).mpr (ye c cy),
      fun aq => xy _ ((test a q c ar qr pair).mpr (Or.inr ⟨(iffPred a ar).mpr aq,rfl⟩))⟩

#print axioms gh_presented_anchor_column
#print axioms gh_protect_actual_setofreals_column
end UltimateL.Intro.RankMarker
