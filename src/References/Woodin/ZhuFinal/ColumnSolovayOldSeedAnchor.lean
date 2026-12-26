import ColumnSolovayEmptySeed
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}}

private theorem reach_read {T : M.Domain} (tr : M.TransitiveSet T)
    (ne : Nonempty {a // M.mem a T}) (n : Nat)
    (x R : (rt_model_l T ne).Domain) :
    tc_real_reach_d (rt_model_l T ne) n x R ↔ tc_real_reach_d M n x.val R.val := by
  induction n generalizing R with
  | zero => exact ⟨congrArg Subtype.val,Subtype.ext⟩
  | succ n ih =>
    refine or_congr ⟨congrArg Subtype.val,Subtype.ext⟩ ⟨?_,?_⟩
    · rintro ⟨a,ha,h⟩
      exact ⟨a.val,ha,(ih a).mp h⟩
    · rintro ⟨a,ha,h⟩
      let b : (rt_model_l T ne).Domain := ⟨a,tr R.val R.property a ha⟩
      exact ⟨b,ha,(ih b).mpr h⟩

/-- In a model with more reals, the named carrier r need not be its
Baire space. Once it is anchored to the actual old real set, the
bounded TC test still forces the literal seed. -/
theorem empty_seed_anchor {T : M.Domain} (tr : M.TransitiveSet T)
    (ne : Nonempty {u // M.mem u T}) (s e r : (rt_model_l T ne).Domain)
    (hit : GhEmptySeed_d s e r) :
    (∀ a,¬M.mem a e.val) ∧ Seed (M:=M) e.val r.val s.val ∧ GhReady_d s := by
  let N := rt_model_l T ne
  have full (a : N.Domain) (y : M.Domain) : M.mem y a.val ↔ ∃ b, N.mem b a ∧ b.val = y :=
    ⟨fun h => ⟨⟨y,tr a.val a.property y h⟩,h,rfl⟩,fun ⟨_,h,q⟩=>q ▸ h⟩
  obtain ⟨_,p,_,_,_,ee,pair,tS,ps,bound,ready⟩ := hit
  have pp : Pair_d M p.val e.val r.val := image_pair_l Subtype.val full pair
  refine ⟨fun u h=>ee ⟨u,tr e.val e.property u h⟩ h,
    ⟨p.val,pp,image_transitive_l Subtype.val full tS,ps,?_⟩,ready⟩
  intro U tu pu x xs
  let a : N.Domain := ⟨x,tr s.val s.property x xs⟩
  rcases bound a xs with h|h|h
  · exact (show p.val=x from (congrArg Subtype.val h).symm) ▸ pu
  · exact (show e.val=x from (congrArg Subtype.val h).symm) ▸ tu p.val pu e.val ((pp e.val).mpr (.inl rfl))
  · exact tc_real_reach_mem_l tu (tu p.val pu r.val ((pp r.val).mpr (.inr rfl))) 4 ((reach_read tr ne 4 a r).mp h)

#print axioms empty_seed_anchor
end EmptyBasis
end UltimateL.Intro.RankMarker
