import UltimateL_WoodinGHUnionHereditaryMap

/-! H(κ⁺) is a single SCS quotient whenever the infinite cardinal κ belongs to the SCS union. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}


include real idx ad dc th in
set_option maxHeartbeats 4100000 in
theorem gh_union_hereditary_quotient (inf : M.IsInfiniteCardinal J w κ)
    (norm : GhPresentedNorm Z w R θ κ) (hart : M.IsHartogsNumber J η κ) (hh : H_d J η X) :
    GhSCSQuotient Z w R f g X := by
  obtain ⟨W,pr⟩ := ZF.exists_cartesianProduct Z J κ κ
  obtain ⟨Y,py⟩ := ZF.exists_powerSet Z W
  obtain ⟨G,H,gf,go,hf,ho,raw⟩ := gh_union_universal Z real ad dc th inf norm pr py
  obtain ⟨C,cf,wf,co,clean⟩ := gh_union_clean Z real ad dc th pr py gf go hf ho @raw
  obtain ⟨E,ef,eo,read⟩ :=
    gh_union_hereditary_map Z real inf.1.1 hart pr py hh gf go cf wf co
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  let test a b := GhUnionEdge (M:=M) R G H C (l a) (r a) (l b) (r b)
  have ep : GhBinaryTest Z w R θ test := by
    intro a b na nb
    have h := gh_union_edge_pc Z real ad dc th @raw @clean
      (gh_real_comp Z real coord.1 na) (gh_real_comp Z real coord.2.1 na)
      (gh_real_comp Z real coord.1 nb) (gh_real_comp Z real coord.2.1 nb)
    exact h
  apply gh_union_of_binary Z real idx ad dc th (ZF.h_transitive_l J Z hh) ef eo (test:=test) @ep
  intro a b u v au bv
  obtain ⟨p,x,P,i,T,F,s,pp,xi,wc,iu⟩ := read _ _ au
  obtain ⟨q,y,Q,j,V,L,t,qq,yj,wc',jv⟩ := read _ _ bv
  have name {a u} (au : Rd_entry_d a u E) :=
    spl a (fn0_of_function_l K ((real.2 _).mp (ef.input_mem_of_pairMember au)))
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (name au) s
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (name bv) t
  exact gh_union_edge_iff Z pr py gf go hf ho cf pp qq xi yj wc wc' iu jv

include real idx ad dc th un in
theorem gh_union_hereditary (inf : M.IsInfiniteCardinal J w κ) (ku : M.mem κ U)
    (hart : M.IsHartogsNumber J η κ) (hh : H_d J η X) : M.mem X U := by
  obtain ⟨o,_,ow⟩ := real.1.1.1
  obtain ⟨_,ai⟩ := inf.2
  obtain ⟨d,dk,_⟩ := ai.1.2.2 o ow
  have norm := (gh_union_norm_iff Z real idx ad dc th un inf.1.1 ⟨d,dk⟩).mp ku
  exact gh_union_carrier_member Z real idx ad dc un
    (gh_union_hereditary_quotient Z real idx ad dc th inf norm hart hh)

#print axioms gh_union_hereditary_quotient
#print axioms gh_union_hereditary
end UltimateL.Intro.RankMarker
