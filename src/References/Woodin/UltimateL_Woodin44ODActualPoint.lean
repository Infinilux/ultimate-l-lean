import UltimateL_Woodin44ODNamedPair

/-! Evaluate the checked two-coordinate name on a genuine local point.
All occurrences of a digit are native set-theoretic naturals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include W
theorem gh_cj_digit_table_entry {p w X F d k : N.Domain} (tab : GhCjActualNameTable W p w X F) :
    Rd_entry_d d k F ↔ ∃ n m, N.mem n w ∧ N.mem m w ∧ KPair_d N d n m ∧ GhCjDigitCode W p X n m k := by
  constructor
  · rintro ⟨q,qd,qF⟩
    obtain ⟨n,hn,m,hm,b,c,bc,qb,h⟩ := (tab q).mp qF
    obtain ⟨rfl,rfl⟩ := I.injective qd qb
    exact ⟨n,m,hn,hm,bc,h⟩
  · rintro ⟨n,m,hn,hm,dp,dc⟩
    obtain ⟨q,qd⟩ := I.total d k
    exact ⟨q,qd,(tab q).mpr ⟨n,hn,m,hm,d,k,dp,qd,dc⟩⟩

theorem gh_cj_local_point_exact {p w X I₀ a F D Y : N.Domain}
    (loc : Baire_d I w X) (digits : N.IsCartesianProduct I Y w w)
    (c : GhCjCodePool W p X I₀) (tab : GhCjActualNameTable W p w X D)
    (ax : N.mem a X)
    (fr : ∀ i, N.mem i F ↔ N.mem i I₀ ∧ ∃ C, GhCjODMin W p C i ∧ N.mem a C) :
    ∀ d, N.mem d a ↔ N.mem d Y ∧ ∃ k, N.mem k F ∧ Rd_entry_d d k D := by
  intro d
  have fn := (loc.2 a).mp ax
  constructor
  · intro da
    obtain ⟨n,m,nm⟩ := fn.1.1 d da
    have rd : Rd_entry_d n m a := ⟨d,nm,da⟩
    have nw := fn.input_mem_of_pairMember rd
    have mw := fn.output_mem_of_pairMember rd
    obtain ⟨k,ki,ck,_⟩ := gh_cj_digit_cylinder W loc c nw mw
    exact ⟨(digits d).mpr ⟨n,nw,m,mw,nm⟩,k,(gh_cj_point_digit_name W ck ki ax fr).mpr rd,
      (gh_cj_digit_table_entry W tab).mpr ⟨n,m,nw,mw,nm,ck⟩⟩
  · rintro ⟨_,k,kF,dk⟩
    obtain ⟨n,m,_,_,dn,dc⟩ := (gh_cj_digit_table_entry W tab).mp dk
    obtain ⟨d',dn',da⟩ := (gh_cj_point_digit_name W dc ((fr k).mp kF).1 ax fr).mp kF
    exact (I.unique dn' dn) ▸ da

include Z W
/-- The lower map is the hereditary-OD inclusion, the upper map the
local Jensen inclusion; this handles both maps, with no simultaneous
real-space equality assumed. -/
theorem gh_cj_point_value_up {H : Structure.{0}} (V : H.Models ZF)
    (i : FullMap H N) (e : FullMap N M) (f : FullMap H M) (comp : ∀ a, f.map a=e.map (i.map a))
    {Y D I₀ : H.Domain} {F a : N.Domain} (fi : N.MemberSubset F (i.map I₀))
    (point : ∀ u, N.mem u a ↔ N.mem u (i.map Y) ∧ ∃ k, N.mem k F ∧ Rd_entry_d u k (i.map D))
    {t : M.Domain} (act : GhCjActivated f Y D (fun k => N.mem (i.map k) F) t) : t=e.map a := by
  apply Z.1.eq_of_same_members
  intro z
  have abs (d k : H.Domain) := image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP V)) W.1 d k D
  constructor
  · intro zt
    obtain ⟨d,k,dY,kF,dk,rfl⟩ := (act z).mp zt
    rw [comp]
    exact e.mem.mpr ((point _).mpr ⟨i.mem.mpr dY,i.map k,kF,(abs d k).mp dk⟩)
  · intro za
    obtain ⟨t,ta,rfl⟩ := (e.full a z).mp za
    obtain ⟨ty,k,kf,tk⟩ := (point t).mp ta
    obtain ⟨d,dY,rfl⟩ := (i.full Y t).mp ty
    obtain ⟨b,_,rfl⟩ := (i.full I₀ k).mp (fi k kf)
    exact (act _).mpr ⟨d,b,dY,kf,(abs d b).mpr tk,comp d⟩

#print axioms gh_cj_local_point_exact
#print axioms gh_cj_point_value_up
end UltimateL.Intro.RankMarker
