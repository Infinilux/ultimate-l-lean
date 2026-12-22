import UltimateL_WoodinGHLabelLift

/-! Restricting a row to a subtree whose sections have full measure
does not change its image measure. The padded representatives can
change outside these sections, but the quotient digits cannot. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {ω P Q T κ F p I C L D H x W G S : M.Domain}
  (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
  (weak : GhWeakPartition Z ω κ) (ord : M.IsOrdinal P) (pk : M.mem P κ)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)
  (sources : ∀ s X, Rd_entry_d s X L ↔ M.mem s I ∧ GhSourceOf (M := M) ω P Q H κ s X)
  (maps : ∀ s f, Rd_entry_d s f D ↔ M.mem s I ∧ GhMapOf (M := M) ω P Q H κ F p s f)

def GhAlong (ω P Q T F x : M.Domain) : Prop :=
  ∀ n s U, M.mem n ω → Fn0_d n ω s → M.MemberSubset s x →
    Rd_entry_d s U F → GhActive (M := M) n P Q T s U

variable (along : GhAlong (M := M) ω P Q T F x)

include Z hw tab along in
theorem gh_thin_encoding {n s A B a b r t : M.Domain}
    (nw : M.mem n ω) (sf : Fn0_d n ω s) (sx : M.MemberSubset s x)
    (car : GhCarrier (M := M) ω P Q T n s B)
    (sub : M.MemberSubset B A) (fn : Fn0_d B κ b)
    (same : ∀ v, M.mem v B → ∀ d, Rd_entry_d v d a ↔ Rd_entry_d v d b)
    (left : GhEncoding (M := M) ω P κ F p n s A a r)
    (right : GhEncoding (M := M) ω P κ F p n s B b t) : r = t := by
  apply left.1.ext_l Z.1 right.1
  intro i hi
  obtain ⟨y,_,iy⟩ := left.1.2.1 i hi
  obtain ⟨z,_,iz⟩ := right.1.2.1 i hi
  obtain ⟨_,u,U,f,uf,us,su,pad,D,G,δ,q,ds,spec,fy⟩ := (left.2 i y).mp iy
  obtain ⟨g,pg,lab⟩ := gh_encoding_at Z tab right sf uf us su iz
  have chart := (rq_ordinal_spec_l Z).mp spec
  obtain ⟨E,eu,hit⟩ := along i u U ((hw.isOrdinal K).transitive n nw i hi)
    uf (fun d hd => sx d (us d hd)) su
  have eq : y = z := by
    refine (chart.read f g y z fy ((gh_label_read Z ds chart).mp lab)).1.mpr ⟨E,eu,?_⟩
    intro v ve
    obtain ⟨vf,h⟩ := hit v ve
    have vb := (car v).mpr ⟨i,hi,vf,u,uf,us,h⟩
    obtain ⟨d,dk,vd⟩ := fn.2.1 v vb
    exact ⟨d,dk,(pad v vf d).mpr (.inl ⟨sub v vb,(same v vb d).mpr vd⟩),
      (pg v vf d).mpr (.inl ⟨vb,vd⟩)⟩
  exact ⟨y,iy,eq.symm ▸ iz⟩

include Z hw tab along in
theorem gh_thin_image {n s A R X f B V Y g U E : M.Domain}
    (nw : M.mem n ω) (sf : Fn0_d n ω s) (sx : M.MemberSubset s x)
    (th : M.MemberSubset T H)
    (full : GhStage (M := M) ω P Q H κ n s A R X)
    (thin : GhStage (M := M) ω P Q T κ n s B V Y)
    (enc : GhEncoder (M := M) ω P κ F p n s A X f)
    (res : GhEncoder (M := M) ω P κ F p n s B Y g)
    (gf : Fn0_d Y E g) (image : GhClubImage (M := M) κ X E f U)
    {N : M.Domain} (im : GhClubImage (M := M) κ Y E g N)
    (ultra : Maximal_d (ℳ := M) E U) (maxN : Maximal_d (ℳ := M) E N) : N = U := by
  have sub : M.MemberSubset B A := by
    intro v vb
    obtain ⟨i,hi,vf,u,uf,us,q,qt,h⟩ := (thin.1 v).mp vb
    exact (full.1 v).mpr ⟨i,hi,vf,u,uf,us,q,th q qt,h⟩
  have le : M.MemberSubset N U := by
    intro d dn
    obtain ⟨de,c,hc,h⟩ := (im d).mp dn
    refine (image d).mpr ⟨de,c,hc,?_⟩
    intro a ha ac r ar
    obtain ⟨b,gb,bc,same⟩ := gh_restrict_correct Z full.2.1 thin.2.1 sub ((full.2.2 a).mp ha) ac
    have bY := (thin.2.2 b).mpr gb
    obtain ⟨t,_,bt⟩ := gf.2.1 b bY
    obtain rfl := gh_thin_encoding Z hw tab along nw sf sx thin.1 sub gb.1 same
      ((gh_encoder_read Z enc).mp ar).2 ((gh_encoder_read Z res).mp bt).2
    exact h b bY bc r bt
  exact Z.1.eq_of_same_members N U fun a => ⟨le a,maxN.2.2 U ultra.1 ultra.2.1 le a⟩

#print axioms gh_thin_encoding
#print axioms gh_thin_image
end UltimateL.Intro.RankMarker
