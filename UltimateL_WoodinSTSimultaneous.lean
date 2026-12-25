import UltimateL_WoodinSTRectangleCode

/-! Simultaneous internal production of strong codes for all the
rectangles. There is no choice over the indices, and no assumption
that the cone products are small. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R S δ z I E V θ : M.Domain}

structure GhSTSimultaneous (w R δ z I E V : M.Domain) : Prop where
  small : M.CardinalLessOrEqual J V δ
  entries : ∀ r, M.mem r V → ∃ X P Q B τ Y, GhSTRaw (M:=M) r X P Q B τ Y ∧
    (∃ e, M.mem e I ∧ GhSTProductBound Z w R δ z e X ∧
        ∀ x, M.mem x Y ↔ M.mem x R ∧ GhSTSpot Z e x z) ∧
    ∃ Hs O Runs Pay, GhLarsonStrongCodeOutput Z w X Hs O Runs Pay P Q B τ Y
  unionEq : ∀ x, M.mem x R →
    (M.mem x E ↔ ∃ r, M.mem r V ∧ ∃ X P Q B τ Y, GhSTRaw (M:=M) r X P Q B τ Y ∧ M.mem x Y)

set_option maxHeartbeats 4500000 in
theorem gh_st_simultaneous (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (inf : M.IsInfiniteCardinal J w δ) (wd : M.mem w δ) (words : Fseq_space_d J w w S)
    (fam : GhSTNativeFamily Z w R δ S z I E) :
    ∃ V, GhSTSimultaneous Z w R δ z I E V := by
  obtain ⟨a,b,c,d,four⟩ := gh_st_four Z real.1
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber Z J w
  obtain ⟨T,F,pc,bc,oc,hc,labels⟩ := gh_larson_atom_labels_exists Z real.1
  have one e (ei : M.mem e I) :=
    gh_st_produce_exists Z real ad dc inf wd fam.zero fam.nat words four hart labels
      (fam.each e ei).1 (fam.each e ei).2
  obtainₛ V,ran,A,af,law := ⟪e ∈ I ↦ r | GhSTProduce(w,R,S,z,a,b,c,d,κ,F,pc,bc,oc,hc,e,r)⟫ using J
  case unique =>
    exact fun e ei _ _ h g => gh_st_produce_unique Z (fam.each e ei).1 labels h g
  have onto : M.IsSetSurjectiveOnto J A I V := by
    intro r rv
    obtain ⟨e,ei,p⟩ := (ran r).mp rv
    exact ⟨e,ei,(law e r).mpr ⟨ei,p⟩⟩
  have info r (rv : M.mem r V) : ∃ X P Q B τ Y, GhSTRaw (M:=M) r X P Q B τ Y ∧
      (∃ e, M.mem e I ∧ GhSTProductBound Z w R δ z e X ∧
        ∀ x, M.mem x Y ↔ M.mem x R ∧ GhSTSpot Z e x z) ∧
      ∃ Hs O Runs Pay, GhLarsonStrongCodeOutput Z w X Hs O Runs Pay P Q B τ Y := by
    obtain ⟨e,ei,p⟩ := (ran r).mp rv
    obtain ⟨r',p',X,P,Q,B,τ,Y,raw,hit,bnd,code⟩ := one e ei
    obtain rfl := gh_st_produce_unique Z (fam.each e ei).1 labels p p'
    exact ⟨X,P,Q,B,τ,Y,raw,⟨e,ei,bnd,hit⟩,code⟩
  refine ⟨V,gh_larson_surjective_image_le_ordinal Z inf.1.1 af onto fam.small,info,?_⟩
  intro x xr
  refine (fam.unionEq x xr).trans ⟨?_,?_⟩
  · rintro ⟨e,ei,hit⟩
    obtain ⟨r,p,X,P,Q,B,τ,Y,raw,read,_⟩ := one e ei
    exact ⟨r,(ran r).mpr ⟨e,ei,p⟩,X,P,Q,B,τ,Y,raw,(read x).mpr ⟨xr,hit⟩⟩
  rintro ⟨r,rv,_,_,_,_,_,_,raw,xy⟩
  obtain ⟨_,_,_,_,_,_,rw',⟨e,ei,_,read⟩,_⟩ := info r rv
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := gh_st_raw_eq raw rw'
  exact ⟨e,ei,((read x).mp xy).2⟩

theorem gh_st_simultaneous_join (th : Theta J R θ) (dt : M.mem δ θ)
    (fam : GhSTSimultaneous Z w R δ z I E V)
    (small : ∀ r, M.mem r V → ∀ X P Q B τ Y, GhSTRaw (M:=M) r X P Q B τ Y → M.MemberSubset X δ) :
    GhSTCodeFamily Z w R θ δ V E := by
  refine ⟨fam.small,?_,?_,fam.unionEq⟩
  · intro r rv
    obtain ⟨X,P,Q,B,τ,Y,raw,_⟩ := fam.entries r rv
    exact ⟨X,P,Q,B,τ,Y,raw⟩
  intro r X P Q B τ Y rv raw
  obtain ⟨_,_,_,_,_,_,raw',_,Hs,O,Runs,Pay,code⟩ := fam.entries r rv
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := gh_st_raw_eq raw raw'
  have le := small r rv X P Q B τ Y raw
  exact ⟨le,KP.ordinal_mem_transitive_of_subset_l K code.ordinal (th.1.mem dt) le th.1.transitive dt,
    Hs,O,Runs,Pay,code⟩

#print axioms gh_st_simultaneous
#print axioms gh_st_simultaneous_join
end UltimateL.Intro.RankMarker
