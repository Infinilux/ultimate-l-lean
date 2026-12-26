import UltimateL_WoodinGHNormCertificateKey
import UltimateL_WoodinGHReadyMapCode
import UltimateL_WoodinGHRealTableFusion

/-! Actual signed continuous code cells with the original f,g pairing.
The map part is tested for totality, single-valuedness and continuity
by the bounded GhReadyMap predicate, not just for a closed graph. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Tag equal to the literal f preserves membership; every other
real tag reverses it. This makes the sign test independent of a
chosen ordinal code or a second unordered pairing. -/
def GhNormSignedCodeCell {b : Basis M} (R f g H p Y : M.Domain) : Prop :=
  M.mem p R ∧ ∃ c a, M.mem c R ∧ M.mem a R ∧ GhCodePair b.w f g c a p ∧
    GhGoodMapCode b R c ∧
    ∀ z, M.mem z Y ↔ M.mem z R ∧ ∃ y, M.mem y R ∧ Read b c z y y ∧
      ((a=f ∧ M.mem y H) ∨ (a≠f ∧ ¬ M.mem y H))

theorem gh_norm_signed_code_cell_sound {b : Basis M} {R f g H p Y : M.Domain}
    (cell : GhNormSignedCodeCell (b:=b) R f g H p Y) :
    GhSignedReducible Z R b.T Y H := by
  obtain ⟨_,c,a,_,_,_,good,hit⟩ := cell
  obtain ⟨h,cont,graph⟩ := gh_good_map_graph Z good
  by_cases ha : a = f
  · refine .inl ⟨h,cont,fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨zr,y,yr,cy,tag⟩ := (hit z).mp hz
      exact ⟨zr,y,(graph z zr y yr).mp cy,tag.elim And.right (fun bad => (bad.1 ha).elim)⟩
    · rintro ⟨zr,y,zy,yh⟩
      have yr := cont.1.output_mem_of_pairMember zy
      exact (hit z).mpr ⟨zr,y,yr,(graph z zr y yr).mpr zy,.inl ⟨ha,yh⟩⟩
  · obtain ⟨C,cm⟩ := cm_exists_l K R H
    refine .inr ⟨C,h,cm,cont,fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨zr,y,yr,cy,tag⟩ := (hit z).mp hz
      exact ⟨zr,y,(graph z zr y yr).mp cy,(cm y).mpr ⟨yr,
        tag.elim (fun pos => (ha pos.1).elim) And.right⟩⟩
    · rintro ⟨zr,y,zy,yC⟩
      obtain ⟨yr,nyH⟩ := (cm y).mp yC
      exact (hit z).mpr ⟨zr,y,yr,(graph z zr y yr).mpr zy,.inr ⟨ha,nyH⟩⟩

/-- Each signed reduction has an actual real code through the same
f,g used by the original test. No continuous selector is extracted
from an arbitrary closed set. -/
theorem gh_norm_signed_code_cell_complete {b : Basis M} {R f g H Y : M.Domain}
    (basis : b.Valid Z R) (idx : Kc_index_d J b.w f g)
    (red : GhSignedReducible Z R b.T Y H) :
    ∃ p, GhNormSignedCodeCell (b:=b) R f g H p Y := by
  have fr := (basis.reals.2 f).mpr (fn0_function_l K idx.fst)
  have build {C h a : M.Domain} (ar : M.mem a R) (cont : Cont_d J b.T R h)
      (ip : Ip_d J R h C Y)
      (sgn : ∀ y, M.mem y R → (M.mem y C ↔ (a=f ∧ M.mem y H) ∨ (a≠f ∧ ¬M.mem y H))) :
      ∃ p, GhNormSignedCodeCell (b:=b) R f g H p Y := by
    obtain ⟨c,cr,good,graph⟩ := gh_good_map_code Z basis cont
    obtain ⟨p,h⟩ := gh_codePair_exists Z basis.reals.1 idx
      (fn0_of_function_l K ((basis.reals.2 c).mp cr)) (fn0_of_function_l K ((basis.reals.2 a).mp ar))
    refine ⟨p,(basis.reals.2 p).mpr (fn0_function_l K h.1),c,a,cr,ar,h,good,fun z => ?_⟩
    refine (ip z).trans ⟨?_,?_⟩
    · rintro ⟨zr,y,zy,yC⟩
      have yr := cont.1.output_mem_of_pairMember zy
      exact ⟨zr,y,yr,(graph z zr y yr).mpr zy,(sgn y yr).mp yC⟩
    · rintro ⟨zr,y,yr,cy,yH⟩
      exact ⟨zr,y,(graph z zr y yr).mp cy,(sgn y yr).mpr yH⟩
  rcases red with ⟨h,cont,ip⟩ | ⟨C,h,cm,cont,ip⟩
  · refine build fr cont ip (fun y _ => ⟨fun yh => .inl ⟨rfl,yh⟩,?_⟩)
    exact fun h => h.elim And.right (fun neg => (neg.1 rfl).elim)
  · obtain ⟨p,pr,q,qr,pq⟩ := UltimateL.Intro.Remark44.distinct Z basis.reals
    have ne : ∃ a, M.mem a R ∧ a≠f := by
      by_cases eq : p=f
      · exact ⟨q,qr,fun qf => pq (eq.trans qf.symm)⟩
      · exact ⟨p,pr,eq⟩
    obtain ⟨a,ar,af⟩ := ne
    refine build ar cont ip (fun y yr => (cm y).trans ?_)
    exact ⟨fun hy => .inr ⟨af,hy.2⟩,
      fun h => h.elim (fun pos => (af pos.1).elim) (fun n => ⟨yr,n.2⟩)⟩

include Z in
/-- Recover the actual signed preimage from any verified good map code
and an actual tag. This also shows that the validity of the unsigned
map code does not depend on which set of reals will be pulled back. -/
theorem gh_norm_signed_code_cell_exists {b : Basis M} {R f g H p c a : M.Domain}
    (pr : M.mem p R) (cr : M.mem c R) (ar : M.mem a R)
    (code : GhCodePair b.w f g c a p) (good : GhGoodMapCode b R c) :
    ∃ Y, GhNormSignedCodeCell (b:=b) R f g H p Y := by
  let w := b.w
  let F := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  obtainₛ Y,law := ⟪z ∈ R | ∃ y ∈ R, Decodes(w,F,U,V,E,d,c,z,y,y) ∧
    ((GhEqual(a,f) ∧ y ∈ H) ∨
      (¬ GhEqual(a,f) ∧ y ∉ H))⟫ using J
  exact ⟨Y,pr,c,a,cr,ar,code,good,law⟩

#print axioms gh_norm_signed_code_cell_sound
#print axioms gh_norm_signed_code_cell_complete
#print axioms gh_norm_signed_code_cell_exists
end UltimateL.Intro.RankMarker