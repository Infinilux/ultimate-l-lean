import UltimateL_WoodinGHOptimalStages

/-! Agreement of two optimal candidates before either cutoff. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w N H D β I p W F G t u i j : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (enum : GhEnumeration (M := M) w N)
    (ob : M.IsOrdinal β) (op : M.IsOrdinal p)
    (bij : M.IsSetBijectionFromTo J H D β)
    (ok : ∀ F t, Rd_entry_d F t W → Fn0_d I D F ∧ Fn0_d w p t)

variable {k s μ ν a b : M.Domain}

include idx enum bij ok hw in
theorem gh_optimal_same (iw : M.mem i w) (jw : M.mem j w)
    (h : GhOptimal (M := M) W N H i F t) (l : GhOptimal (M := M) W N H j G u)
    (ki : M.mem k i) (kj : M.mem k j) : GhSame (M := M) N H F t G u k := by
  have ow := hw.isOrdinal K
  obtainₛ B,r := ⟪n ∈ i | n ∈ j ∧ ¬ GhSame(N,H,F,t,G,u,n)⟫
  apply Classical.byContradiction
  intro bad
  obtain ⟨n,nb,min⟩ := KP.mem_minimal_exists_d K ⟨k,(r k).mpr ⟨ki,kj,bad⟩⟩
  obtain ⟨ni,nj,no⟩ := (r n).mp nb
  have past : GhPast (M := M) N H F t G u n := fun z zn => Classical.byContradiction
    fun q => min z ((r z).mpr ⟨(ow.mem iw).transitive n ni z zn,(ow.mem jw).transitive n nj z zn,q⟩) zn
  have nw := ow.transitive i iw n ni
  obtain ⟨d,c,_,_,first⟩ := gh_letter Z idx enum bij ok h.1 nw
  obtain ⟨e,f,_,_,last⟩ := gh_letter Z idx enum bij ok l.1 nw
  obtain ⟨de,cf⟩ := h.2 n ni G u l.1 past d c e f first last
  obtain ⟨ed,fc⟩ := l.2 n nj F t h.1 (fun z zn x y => (past z zn x y).symm) e f d c last first
  obtain rfl := Z.1.eq_of_same_members d e fun x => ⟨de x,ed x⟩
  obtain rfl := Z.1.eq_of_same_members c f fun x => ⟨cf rfl x,fc rfl x⟩
  apply no
  intro x y
  constructor
  · intro xy
    obtain ⟨rfl,rfl⟩ := gh_letter_unique Z enum bij ok h.1 first xy
    exact last
  · intro xy
    obtain ⟨rfl,rfl⟩ := gh_letter_unique Z enum bij ok l.1 last xy
    exact first

include idx enum bij ok hw in
theorem gh_optimal_entries (iw : M.mem i w) (jw : M.mem j w)
    (h : GhOptimal (M := M) W N H i F t) (l : GhOptimal (M := M) W N H j G u)
    (ki : M.mem k i) (kj : M.mem k j) :
    (∀ s, Rd_entry_d k s N → ∀ μ, Rd_entry_d s μ F ↔ Rd_entry_d s μ G) ∧
      ∀ a, Rd_entry_d k a t ↔ Rd_entry_d k a u := by
  have same := gh_optimal_same Z hw idx enum bij ok iw jw h l ki kj
  obtain ⟨d,c,_,_,first⟩ := gh_letter Z idx enum bij ok h.1 ((hw.isOrdinal K).transitive i iw k ki)
  obtain ⟨s,U,ks,su,ud,kc⟩ := first
  obtain ⟨r,V,kr,rv,vd,kc'⟩ := (same d c).mp ⟨s,U,ks,su,ud,kc⟩
  obtain rfl := enum.2.1 _ _ _ ks kr
  obtain rfl := bij.1.2 _ _ _ ud vd
  obtain ⟨ff,tf⟩ := ok F t h.1
  obtain ⟨gf,uf⟩ := ok G u l.1
  constructor
  · intro r kr μ
    obtain rfl := enum.2.1 _ _ _ ks kr
    exact ⟨fun sm => (fn0_function_l K ff).1.2 _ _ _ su sm ▸ rv,
      fun sm => (fn0_function_l K gf).1.2 _ _ _ rv sm ▸ su⟩
  · intro a
    exact ⟨fun ka => (fn0_function_l K tf).1.2 _ _ _ kc ka ▸ kc',
      fun ka => (fn0_function_l K uf).1.2 _ _ _ kc' ka ▸ kc⟩

#print axioms gh_optimal_same
#print axioms gh_optimal_entries
end UltimateL.Intro.RankMarker
