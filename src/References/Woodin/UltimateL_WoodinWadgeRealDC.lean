import UltimateL_WoodinWadgeOrdinalQuotient
import UltimateL_SteelGraph

/-! # The dependent-choice step of Martin–Monk uses only real codes

Below a fixed real set every Wadge predecessor can be coded by one
real coding a continuous reduction graph. A missing minimum in a
family of sets of reals therefore gives an internal descending
sequence by dependent choice on a subset of the reals. No dependent
choice on a family of subsets of reals is assumed. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Sealing Reduction Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- DC restricted to actual subsets of this real carrier. -/
def DcOnRealSubsets (w R : M.Domain) : Prop :=
  ∀ X L c, M.MemberSubset X R → M.mem c X →
    (∀ x, M.mem x X → ∃ y, M.mem y X ∧ M.PairMember I x y L) →
    ∃ g, Dc_chain_d I w X L c g

theorem dc_on_real_subsets_of_dc {w R : M.Domain} (dc : Dc_d I w) :
    DcOnRealSubsets Z w R :=
  fun X L c _ => dc X L c

def InternalWadgeDescent (w R P f : M.Domain) : Prop :=
  M.IsSetFunctionFromTo I f w P ∧
    ∀ i j A B, M.SuccessorOf j i → Rd_entry_d (M:=M) i A f → Rd_entry_d (M:=M) j B f →
      WadgeStrict w R B A

set_predicate CodePreimage / codePreimage_m (v R T U V E d c B A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ R ∧ ∃ y ∈ R, y ∈ B ∧ Decodes(v,T,U,V,E,d,c,x,y,x)⟫

def RealCodePreimage (b : Basis M) (R c B A : M.Domain) : Prop :=
  CodePreimage b.w R b.T b.U b.V b.E b.d c B A

/-- Continuity has an internal real code, and the actual preimage
is recovered by one fixed first-order formula using this code. -/
theorem real_code_of_wadge_preimage {w R A B : M.Domain}
    (real : Baire_d I w R) {b : Basis M} (basis : b.Valid Z R)
    (sub : M.MemberSubset A R) (red : WadgeRed w R A B) :
    ∃ c, M.mem c R ∧ RealCodePreimage b R c B A := by
  obtain ⟨h,map,law⟩ := red
  obtain ⟨G,closed,readG⟩ := closed_graph Z basis.reals basis.finite
    (show Map (M:=M) b.w R h from (real.1.eq_l Z.1 basis.reals.1) ▸ map)
  obtain ⟨c,cr,read⟩ := code_closed basis closed
  refine ⟨c,cr,fun x => ⟨?_,?_⟩⟩
  · intro xa
    have xr := sub x xa
    obtain ⟨y,yr,xy⟩ := map.1.2.1 x xr
    exact ⟨xr,y,yr,(law x xr y yr xy).mp xa,
      (read x xr y yr x xr).mpr ((readG x xr y yr x xr).mpr xy)⟩
  · rintro ⟨xr,y,yr,yb,code⟩
    exact (law x xr y yr ((readG x xr y yr x xr).mp ((read x xr y yr x xr).mp code))).mpr yb

/-- Localize a no-minimum family to the real-coded predecessors of
one actual member, then let real-dependent choice act on the codes.
The resulting descending sequence is an actual set of the model. -/
theorem internal_wadge_minimal_of_no_descent_dc_reals {w R P : M.Domain}
    (real : Baire_d I w R) (power : M.IsPowerSetOf P R)
    (dc : DcOnRealSubsets Z w R)
    (noDescent : ∀ f, ¬ InternalWadgeDescent Z w R P f) :
    InternalWadgeMinimal w R P := by
  let hZF := Z
  intro S sub ⟨B,bS⟩
  apply Classical.byContradiction
  intro noMinimum
  have next A (aS : M.mem A S) : ∃ A', M.mem A' S ∧ WadgeStrict w R A' A := by
    apply Classical.byContradiction
    intro no
    exact noMinimum ⟨A,aS,fun A' aS' lt => no ⟨A',aS',lt⟩⟩
  obtain ⟨b,basis⟩ := basis_exists Z real
  let v := b.w
  let T := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  obtainₛ C,codes := ⟪c ∈ R | ∃ A ∈ S,
    WadgeRed(w,R,A,B) ∧ CodePreimage(v,R,T,U,V,E,d,c,B,A)⟫
  obtainₛ L,rel,edges := ⟪c, k ∈ C | ∃ A ∈ S, ∃ A' ∈ S,
    CodePreimage(v,R,T,U,V,E,d,c,B,A) ∧ CodePreimage(v,R,T,U,V,E,d,k,B,A') ∧
    WadgeStrict(w,R,A',A)⟫ using I
  have initRed := reduces_refl Z real (A:=B)
  obtain ⟨seed,seedR,seedCode⟩ := real_code_of_wadge_preimage Z real basis ((power B).mp (sub B bS)) initRed
  have seedC := (codes seed).mpr ⟨seedR,B,bS,initRed,seedCode⟩
  have total c (hc : M.mem c C) : ∃ e, M.mem e C ∧ Rd_entry_d (M:=M) c e L := by
    obtain ⟨_,A,aS,red,read⟩ := (codes c).mp hc
    obtain ⟨A',aS',lt⟩ := next A aS
    have red' := reduces_trans Z real lt.1 red
    obtain ⟨e,er,read'⟩ := real_code_of_wadge_preimage Z real basis ((power A').mp (sub A' aS')) red'
    have ec := (codes e).mpr ⟨er,A',aS',red',read'⟩
    exact ⟨e,ec,(edges c e).mpr ⟨hc,ec,A,aS,A',aS',read,read',lt⟩⟩
  obtain ⟨g,gf,_,chain⟩ := dc C L seed (fun c hc => ((codes c).mp hc).1) seedC total
  have unique (c A A' : M.Domain) (a : RealCodePreimage b R c B A) (a' : RealCodePreimage b R c B A') :
      A = A' := Z.1.eq_of_same_members A A' (fun x => (a x).trans (a' x).symm)
  obtainₛ f,ff,read := ⟪i ∈ w ↦ A ∈ P | A ∈ P ∧ ∃ c ∈ C,
    rd_entry0_sat_l(i,c,g) ∧ CodePreimage(v,R,T,U,V,E,d,c,B,A)⟫ using I
  case total =>
    intro i iw
    obtain ⟨c,hc,ic⟩ := gf.2.2 i iw
    obtain ⟨_,A,As,_,r⟩ := (codes c).mp hc
    exact ⟨A,sub A As,c,hc,ic,r⟩
  case unique =>
    rintro i _ A A' ⟨_,c,_,ic,r⟩ ⟨_,e,_,ie,r'⟩
    obtain rfl := gf.1.2 i c e ic ie
    exact unique c A A' r r'
  apply noDescent f
  refine ⟨ff,?_⟩
  intro i j A A' succ ia ja'
  obtain ⟨_,_,c,hc,ic,r⟩ := (read i A).mp ia
  obtain ⟨_,_,e,he,je,r'⟩ := (read j A').mp ja'
  obtain ⟨_,_,X,_,Y,_,xc,ye,lt⟩ := (edges c e).mp (chain i j c e succ ic je)
  exact unique c X A xc r ▸ unique e Y A' ye r' ▸ lt

include Z in
/-- Once the internal minimum statement holds, a descending internal
ω-sequence is impossible: its actual range would have no minimum. -/
theorem no_internal_wadge_descent_of_minimal {w R P : M.Domain} (hw : M.IsOmega w)
    (minimal : InternalWadgeMinimal w R P) :
    ∀ f, ¬ InternalWadgeDescent Z w R P f := by
  intro f hf
  obtain ⟨C,ran⟩ := ZF.exists_range_of_setFunction Z I hf.1.1 hf.1.2.1
  have subset : M.MemberSubset C P := fun x hx => by
    obtain ⟨i,ix⟩ := (ran x).mp hx
    exact hf.1.output_mem_of_pairMember ix
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨x,_,zx⟩ := hf.1.2.2 z zw
  obtain ⟨A,aC,min⟩ := minimal C subset ⟨x,(ran x).mpr ⟨z,zx⟩⟩
  obtain ⟨i,ia⟩ := (ran A).mp aC
  obtain ⟨j,succ,jw⟩ := hw.1.2 i (hf.1.input_mem_of_pairMember ia)
  obtain ⟨B,_,jb⟩ := hf.1.2.2 j jw
  exact min B ((ran B).mpr ⟨j,jb⟩) (hf.2 i j A B succ ia jb)

theorem internal_wadge_minimal_iff_no_descent_dc_reals {w R P : M.Domain}
    (real : Baire_d I w R) (power : M.IsPowerSetOf P R)
    (dc : DcOnRealSubsets Z w R) :
    InternalWadgeMinimal w R P ↔ ∀ f, ¬ InternalWadgeDescent Z w R P f :=
  ⟨no_internal_wadge_descent_of_minimal Z real.1,internal_wadge_minimal_of_no_descent_dc_reals Z real power dc⟩

#print axioms dc_on_real_subsets_of_dc
#print axioms real_code_of_wadge_preimage
#print axioms internal_wadge_minimal_of_no_descent_dc_reals
#print axioms no_internal_wadge_descent_of_minimal
#print axioms internal_wadge_minimal_iff_no_descent_dc_reals
end UltimateL.Intro.WeakCollapse

