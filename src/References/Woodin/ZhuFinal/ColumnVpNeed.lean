import ColumnVpFilterEnum
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpNeed / vpNeed_m (C B L z E T y play h tu td te tv t i j k) in M :=
  ⟪(t=tu → ∀ p q r,VpHEntry(play,h,i,p) → rd_entry0_sat_l(j,q,play) →
    VpHEntry(play,h,k,r) → q ∈ C → q ≠ z → rd_entry0_sat_l(p,q,L) → r=q) ∧
    (t=td → ∀ p q r,VpHEntry(play,h,i,p) → VpHEntry(play,h,j,q) →
      VpHEntry(play,h,k,r) → rd_entry0_sat_l(r,p,L) ∧ rd_entry0_sat_l(r,q,L)) ∧
    (t=te → ∀ p r,rd_entry0_sat_l(i,p,play) → VpHEntry(play,h,k,r) →
      p ∈ B → rd_entry0_sat_l(p,r,E)) ∧
    (t=tv → ∀ n r,rd_entry0_sat_l(i,n,y) → VpHEntry(play,h,k,r) →
      ∃ a,kpair0_sat_l(a,i,n) ∧ rd_entry0_sat_l(r,a,T))⟫

include Z in
theorem vp_need_exists {w Q C B L z E T y play h P H tu td te tv t i j : M.Domain}
    (_hw : M.IsOmega w) (pf : M.IsSetFunctionFromTo J play w Q) (hf : M.IsSetFunctionFromTo J h w w)
    (yf : M.IsSetFunctionFromTo J y w w) (pr : VpPlayRange (M:=M) w play P)
    (enum : ∀ p,M.mem p H ↔ ∃ i,M.mem i w ∧ VpHEntry (M:=M) play h i p)
    (filt : VpInducedFilter (M:=M) C L z P H)
    (dense : ∀ p,M.mem p B → M.mem p P → ∃ q,M.mem q H ∧ Rd_entry_d p q E)
    (digit : ∀ a,M.mem a y ↔ ∃ p,M.mem p H ∧ Rd_entry_d p a T)
    (iw : M.mem i w) (jw : M.mem j w)
    (distinct : tu≠td ∧ tu≠te ∧ tu≠tv ∧ td≠te ∧ td≠tv ∧ te≠tv) :
    ∃ k,M.mem k w ∧ VpNeed (M:=M) C B L z E T y play h tu td te tv t i j k := by
  obtain ⟨p,pQ,ip⟩ := vp_hentry_total Z pf hf iw
  obtain ⟨q,qQ,jq⟩ := pf.2.2 j jw
  have ph := (enum p).mpr ⟨i,iw,ip⟩
  have qP := (pr q).mpr ⟨j,jw,jq⟩
  have ext {a b : M.Domain} (eq : ∀ x,M.mem x a ↔ M.mem x b) : a=b := Z.1.eq_of_same_members _ _ eq
  have up : ∃ k,M.mem k w ∧ ∀ a b r,VpHEntry (M:=M) play h i a → Rd_entry_d j b play →
      VpHEntry (M:=M) play h k r → M.mem b C → (¬∀ x,M.mem x b ↔ M.mem x z) →
      Rd_entry_d a b L → (∀ x,M.mem x r ↔ M.mem x b) := by
    by_cases ok : M.mem q C ∧ (¬∀ x,M.mem x q ↔ M.mem x z) ∧ Rd_entry_d p q L
    · obtain ⟨k,kw,kq⟩ := (enum q).mp (filt.2.2.1 p ph q qP ok)
      refine ⟨k,kw,?_⟩
      intro a b r ia jb kr bc ne ab
      obtain rfl := vp_hentry_unique Z pf hf kr kq
      obtain rfl := pf.1.2 _ _ _ jb jq
      exact fun _=>Iff.rfl
    · refine ⟨i,iw,?_⟩
      intro a b r ia jb kr bc ne ab
      obtain rfl := vp_hentry_unique Z pf hf ia ip
      obtain rfl := pf.1.2 _ _ _ jb jq
      exact (ok ⟨bc,ne,ab⟩).elim
  have dr : ∃ k,M.mem k w ∧ ∀ a b r,VpHEntry (M:=M) play h i a →
      VpHEntry (M:=M) play h j b → VpHEntry (M:=M) play h k r →
      Rd_entry_d r a L ∧ Rd_entry_d r b L := by
    obtain ⟨b,bQ,jb⟩ := vp_hentry_total Z pf hf jw
    obtain ⟨r,rh,rp,rb⟩ := filt.2.2.2 p ph b ((enum b).mpr ⟨j,jw,jb⟩)
    obtain ⟨k,kw,kr⟩ := (enum r).mp rh
    refine ⟨k,kw,?_⟩
    intro a b' r' ia jb' kr'
    obtain rfl := vp_hentry_unique Z pf hf ia ip
    obtain rfl := vp_hentry_unique Z pf hf jb' jb
    obtain rfl := vp_hentry_unique Z pf hf kr' kr
    exact ⟨rp,rb⟩
  have dd : ∃ k,M.mem k w ∧ ∀ a r,Rd_entry_d i a play →
      VpHEntry (M:=M) play h k r → M.mem a B → Rd_entry_d a r E := by
    obtain ⟨a,aQ,ia⟩ := pf.2.2 i iw
    by_cases ab : M.mem a B
    · obtain ⟨r,rh,ar⟩ := dense a ab ((pr a).mpr ⟨i,iw,ia⟩)
      obtain ⟨k,kw,kr⟩ := (enum r).mp rh
      refine ⟨k,kw,?_⟩
      intro a' r' ia' kr' _
      obtain rfl := pf.1.2 _ _ _ ia' ia
      obtain rfl := vp_hentry_unique Z pf hf kr' kr
      exact ar
    · refine ⟨i,iw,?_⟩
      intro a' r ia' kr a'b
      obtain rfl := pf.1.2 _ _ _ ia' ia
      exact (ab a'b).elim
  have dg : ∃ k,M.mem k w ∧ ∀ n r,Rd_entry_d i n y →
      VpHEntry (M:=M) play h k r → ∃ a,KPair_d M a i n ∧ Rd_entry_d r a T := by
    obtain ⟨n,nw,in'⟩ := yf.2.2 i iw
    obtain ⟨a,ai,ay⟩ := in'
    obtain ⟨r,rh,ra⟩ := (digit a).mp ay
    obtain ⟨k,kw,kr⟩ := (enum r).mp rh
    refine ⟨k,kw,?_⟩
    intro n' r' in'' kr'
    have in' : Rd_entry_d i n y := ⟨a,ai,ay⟩
    obtain rfl := yf.1.2 _ _ _ in'' in'
    obtain rfl := vp_hentry_unique Z pf hf kr' kr
    exact ⟨a,ai,ra⟩
  rcases distinct with ⟨ud,ue,uv,de,dv,ev⟩
  by_cases u : t=tu
  · subst t
    obtain ⟨k,kw,h⟩ := up
    exact ⟨k,kw,fun _=>h,fun e=>(ud (ext e)).elim,fun e=>(ue (ext e)).elim,fun e=>(uv (ext e)).elim⟩
  by_cases d : t=td
  · subst t
    obtain ⟨k,kw,h⟩ := dr
    exact ⟨k,kw,fun e=>(u (ext e)).elim,fun _=>h,fun e=>(de (ext e)).elim,fun e=>(dv (ext e)).elim⟩
  by_cases e : t=te
  · subst t
    obtain ⟨k,kw,h⟩ := dd
    exact ⟨k,kw,fun a=>(u (ext a)).elim,fun a=>(d (ext a)).elim,fun _=>h,fun a=>(ev (ext a)).elim⟩
  by_cases v : t=tv
  · subst t
    obtain ⟨k,kw,h⟩ := dg
    exact ⟨k,kw,fun a=>(u (ext a)).elim,fun a=>(d (ext a)).elim,fun a=>(e (ext a)).elim,fun _=>h⟩
  exact ⟨i,iw,fun a=>(u (ext a)).elim,fun a=>(d (ext a)).elim,fun a=>(e (ext a)).elim,fun a=>(v (ext a)).elim⟩

#print axioms vp_need_exists
end UltimateL.RouteCol
