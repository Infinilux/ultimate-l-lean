import UltimateL_WoodinIssue30CaptureUnion
/-!
# Steel 6.7: extend every countable unsuccessful history

Membership in every earlier protected power set is preserved all the
way to the union. Thus a least missed height genuinely increases.
-/
namespace UltimateL.Intro.WeakCollapse.Steel67
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ A U X Y T G δ ε V W P R : M.Domain}


structure Base (w χ H X : M.Domain) : Prop where
  reg : M.IsRegularCardinal I χ
  high : M.mem w χ
  her : H_d I χ H
  model : Bh_elem_d I w H X
  count : M.CardinalLessOrEqual I X w
  inside : M.mem w X

def Success (w A U H X : M.Domain) : Prop :=
  ∃ Y, Bh_elem_d I w H Y ∧ M.CardinalLessOrEqual I Y w ∧ M.MemberSubset X Y ∧
    (∀ z, M.mem z U → (M.mem z Y ↔ M.mem z X)) ∧ Ready C w A Y

variable {C} {s i j L : M.Domain}
namespace Trail
variable (run : Trail C w A U H X s i)
include run

theorem keep
    (read : ∀ z, M.mem z L ↔ M.mem z X ∨ ∃ j δ Y, Row C s j δ Y ∧ M.mem z Y)
    (r : Row C s j δ Y) :
    M.MemberSubset Y L ∧ Lock C Y L δ := by
  have yl : M.MemberSubset Y L := fun z hz => (read z).mpr (.inr ⟨j,δ,Y,r,hz⟩)
  refine ⟨yl,fun V rank z zv => ⟨?_,yl z⟩⟩
  intro zl
  rcases (read z).mp zl with zx|⟨e,ε,W,t,zw⟩
  · exact (run.row r).1.2.2.2.1 z zx
  · rcases run.compare r t with old|later
    · exact old.1 z zw
    · exact (((run.row t).2.2 j δ Y later.2 r).2.2 V rank z zv).mp zw

theorem extend (a : Heights C w A U Λ) (hw : M.IsOmega w) (base : Base C w χ H X)
    (book : Book C w A U T G) (tx : M.mem T X) (gx : M.mem G X)
    (fail : ¬ Success C w A U H X) (ci : M.CardinalLessOrEqual I i w) :
    ∃ p, Next C w A U H X s p := by
  obtain ⟨L,el,cl,read⟩ := run.limit hw base.model base.count ci
  have xl : M.MemberSubset X L := fun z zx => (read z).mpr (.inl zx)
  have guard (z) (zu : M.mem z U) : M.mem z L ↔ M.mem z X := by
    refine ⟨fun zl => ?_,xl z⟩
    rcases (read z).mp zl with zx|⟨j,δ,Y,r,zy⟩
    · exact zx
    · exact ((run.row r).1.2.2.2.2.1 z zu).mp zy
  have bad : ¬ Ready C w A L := fun h => fail ⟨L,el,cl,xl,guard,h⟩
  obtain ⟨δ,Y,da,dl,miss,ey,cy,ly,low,freeze,done⟩ := book.repair a hw
    base.reg base.high base.her el cl (xl w base.inside) (xl T tx) (xl G gx) bad
  obtain ⟨p,pair⟩ := I.total δ Y
  refine ⟨p,δ,Y,pair,⟨da,ey,cy,fun z h => ly z (xl z h),fun z h =>
    (low z h).trans (guard z h),done⟩,(read δ).mp dl,?_⟩
  intro j ε W t
  obtain ⟨wl,locked⟩ := run.keep read t
  obtain ⟨ea,_,_,_,_,complete⟩ := (run.row t).1
  have good := locked.save_done (a.ord.mem (a.sub ε ea)) wl complete
  have earlier : M.mem ε δ := by
    rcases a.ord.wellOrder.linear.compare δ (a.sub δ da) ε (a.sub ε ea) with eq|lt|gt
    · exact False.elim (miss (good δ da dl (.inr (Z.1.eq_of_same_members δ ε eq))))
    · exact False.elim (miss (good δ da dl (.inl lt)))
    · exact gt
  exact ⟨earlier,fun z h => ly z (wl z h),fun V rank z zv =>
    (freeze ε ea earlier V rank z zv).trans (locked V rank z zv)⟩

end Trail

theorem long_search (a : Heights C w A U Λ) (hw : M.IsOmega w) (base : Base C w χ H X)
    (book : Book C w A U T G) (tx : M.mem T X) (gx : M.mem G X)
    (fail : ¬ Success C w A U H X) {μ} (hμ : M.IsHartogsNumber I μ w) :
    ∃ s, Trail C w A U H X s μ := by
  apply ZFC.transfinite_dependent_choice_l I C hw hμ.1 step (start M w A U H X)
  intro i s lt run
  obtain ⟨p,hp⟩ := Trail.extend run a hw base book tx gx fail ((hμ.2 i (hμ.1.mem lt)).mp lt)
  exact ⟨p,(read C s p).mpr hp⟩

#print axioms long_search
end UltimateL.Intro.WeakCollapse.Steel67
