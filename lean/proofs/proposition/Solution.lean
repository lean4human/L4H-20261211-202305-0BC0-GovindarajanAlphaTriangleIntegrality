import Target

private def isIdeal0BC0 (r m : ℕ) (D : Finset (Multiset (Fin r))) : Prop :=
  D.card = m ∧ ∀ x ∈ D, 2 ≤ x.card ∧ ∀ y ≤ x, 2 ≤ y.card → y ∈ D

private def supp0BC0 {r : ℕ} (D : Finset (Multiset (Fin r))) : Finset (Fin r) :=
  D.biUnion Multiset.toFinset

private lemma mem_supp0BC0 {r : ℕ} {D : Finset (Multiset (Fin r))} {v : Fin r} :
    v ∈ supp0BC0 D ↔ ∃ x ∈ D, v ∈ x := by
  simp [supp0BC0]

private lemma exists_le_card_eq0BC0 {α : Type*} (x : Multiset α) {j : ℕ} (hj : j ≤ x.card) :
    ∃ y ≤ x, y.card = j := by
  refine Quot.inductionOn x (fun l hj => ?_) hj
  refine ⟨↑(l.take j), ?_, ?_⟩
  · exact Multiset.coe_le.mpr (List.take_sublist j l).subperm
  · have hjl : j ≤ l.length := by simpa using hj
    simp [List.length_take, Nat.min_eq_left hjl]

private lemma card_le_succ_of_isIdeal0BC0 {r m : ℕ} {D : Finset (Multiset (Fin r))}
    (hD : isIdeal0BC0 r m D) {x : Multiset (Fin r)} (hx : x ∈ D) : x.card ≤ m + 1 := by
  have hsub : ∀ j, 2 ≤ j → j ≤ x.card → ∃ y ∈ D, y.card = j := by
    intro j hj2 hjx
    obtain ⟨y, hyx, hyc⟩ := exists_le_card_eq0BC0 x hjx
    exact ⟨y, (hD.2 x hx).2 y hyx (hyc ▸ hj2), hyc⟩
  have hIcc : Finset.Icc 2 x.card ⊆ D.image Multiset.card := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨y, hyD, hyc⟩ := hsub j hj.1 hj.2
    exact Finset.mem_image.mpr ⟨y, hyD, hyc⟩
  have hcard : (Finset.Icc 2 x.card).card ≤ D.card :=
    (Finset.card_le_card hIcc).trans Finset.card_image_le
  rw [Nat.card_Icc, hD.1] at hcard
  have hx2 : 2 ≤ x.card := (hD.2 x hx).1
  omega

private lemma finite_isIdeal0BC0 (r m : ℕ) :
    Finite {D : Finset (Multiset (Fin r)) // isIdeal0BC0 r m D} := by
  let f : {D : Finset (Multiset (Fin r)) // isIdeal0BC0 r m D} →
      Finset (Fin r → Fin (m + 2)) :=
    fun D => D.1.image (fun x i =>
      if h : x.count i < m + 2 then ⟨x.count i, h⟩ else ⟨0, by omega⟩)
  refine Finite.of_injective f ?_
  intro D1 D2 hEq
  ext x
  have hkey : ∀ (A : {D : Finset (Multiset (Fin r)) // isIdeal0BC0 r m D})
      (y : Multiset (Fin r)), y ∈ A.1 →
      (fun i => if h : y.count i < m + 2 then ⟨y.count i, h⟩ else ⟨0, by omega⟩) ∈ f A := by
    intro A y hy
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  have hrec : ∀ (A : {D : Finset (Multiset (Fin r)) // isIdeal0BC0 r m D})
      (y z : Multiset (Fin r)), y ∈ A.1 →
      (∀ i : Fin r, (if h : y.count i < m + 2 then (⟨y.count i, h⟩ : Fin (m + 2)) else ⟨0, by omega⟩) =
        (if h : z.count i < m + 2 then ⟨z.count i, h⟩ else ⟨0, by omega⟩)) →
      z.card ≤ m + 1 → y = z := by
    intro A y z hy hfun hz
    have hyc : y.card ≤ m + 1 := card_le_succ_of_isIdeal0BC0 A.2 hy
    ext i
    have hyi : y.count i < m + 2 := Nat.lt_of_le_of_lt ((Multiset.count_le_card i y).trans hyc) (by omega)
    have hzi : z.count i < m + 2 := Nat.lt_of_le_of_lt ((Multiset.count_le_card i z).trans hz) (by omega)
    have hi := hfun i
    simp only [hyi, hzi, ↓reduceDIte] at hi
    exact congrArg Fin.val hi
  constructor
  · intro hx
    have hmem : (fun i => if h : x.count i < m + 2 then ⟨x.count i, h⟩ else ⟨0, by omega⟩) ∈ f D2 := by
      rw [← hEq]; exact hkey D1 x hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
    have hy_eq : y = x := hrec D2 y x hy (congrFun hyx) (card_le_succ_of_isIdeal0BC0 D1.2 hx)
    rwa [← hy_eq]
  · intro hx
    have hmem : (fun i => if h : x.count i < m + 2 then ⟨x.count i, h⟩ else ⟨0, by omega⟩) ∈ f D1 := by
      rw [hEq]; exact hkey D2 x hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
    have hy_eq : y = x := hrec D1 y x hy (congrFun hyx) (card_le_succ_of_isIdeal0BC0 D2.2 hx)
    rwa [← hy_eq]

private lemma card_supp_le_two_mul {r m : ℕ} {D : Finset (Multiset (Fin r))}
    (hD : isIdeal0BC0 r m D) : (supp0BC0 D).card ≤ 2 * m := by
  let D2 : Finset (Multiset (Fin r)) := D.filter (fun x => x.card = 2)
  have hsub : supp0BC0 D ⊆ supp0BC0 D2 := by
    intro v hv
    rw [mem_supp0BC0] at hv ⊢
    obtain ⟨x, hxD, hvx⟩ := hv
    have hx2 : 2 ≤ x.card := (hD.2 x hxD).1
    obtain ⟨x', rfl⟩ := Multiset.exists_cons_of_mem hvx
    have hx'pos : 0 < x'.card := by simp at hx2; omega
    obtain ⟨w, hwx'⟩ := Multiset.card_pos_iff_exists_mem.mp hx'pos
    let y : Multiset (Fin r) := v ::ₘ w ::ₘ 0
    have hyx : y ≤ v ::ₘ x' := by
      rw [Multiset.cons_le_cons_iff]
      exact Multiset.singleton_le.mpr hwx'
    have hyD : y ∈ D := (hD.2 (v ::ₘ x') hxD).2 y hyx (by simp [y])
    refine ⟨y, Finset.mem_filter.mpr ⟨hyD, by simp [y]⟩, by simp [y]⟩
  calc (supp0BC0 D).card
      ≤ (supp0BC0 D2).card := Finset.card_le_card hsub
    _ ≤ D2.sum (fun x => x.toFinset.card) := Finset.card_biUnion_le
    _ ≤ D2.sum (fun x => x.card) :=
        Finset.sum_le_sum (fun x _ => Multiset.toFinset_card_le x)
    _ = D2.sum (fun _ => 2) :=
        Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
    _ = 2 * D2.card := by simp [mul_comm]
    _ ≤ 2 * D.card := Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)
    _ = 2 * m := by rw [hD.1]

private def FullIdeal0BC0 (k m : ℕ) :=
  {D : Finset (Multiset (Fin k)) // isIdeal0BC0 k m D ∧ supp0BC0 D = Finset.univ}

private lemma finite_fullIdeal0BC0 (k m : ℕ) : Finite (FullIdeal0BC0 k m) := by
  have := finite_isIdeal0BC0 k m
  exact Finite.of_injective
    (fun D : FullIdeal0BC0 k m => (⟨D.1, D.2.1⟩ : {D : Finset (Multiset (Fin k)) // isIdeal0BC0 k m D}))
    (fun a b h => by cases a; cases b; simp at h; subst h; rfl)

private noncomputable def mapIdealEquiv0BC0 {r k m : ℕ} (S : Finset (Fin r)) (hS : S.card = k) :
    FullIdeal0BC0 k m ≃ {D : Finset (Multiset (Fin r)) // isIdeal0BC0 r m D ∧ supp0BC0 D = S} := by
  let e : Fin k ≃ S := (S.orderIsoOfFin hS).toEquiv
  let emb : Fin k ↪ Fin r := ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  let pull (y : Multiset (Fin r)) (hy : ∀ v ∈ y, v ∈ S) : Multiset (Fin k) :=
    y.attach.map (fun v => e.symm ⟨v.1, hy v.1 v.2⟩)
  have hpull_map : ∀ (y : Multiset (Fin r)) (hy : ∀ v ∈ y, v ∈ S),
      (pull y hy).map emb = y := by
    intro y hy
    dsimp [pull]
    rw [Multiset.map_map]
    have hcomp : (emb ∘ fun v : {v // v ∈ y} => e.symm ⟨v.1, hy v.1 v.2⟩) = Subtype.val := by
      funext v
      change (e (e.symm ⟨v.1, hy v.1 v.2⟩)).1 = v.1
      simp
    rw [hcomp, Multiset.attach_map_val]
  let f : Finset (Multiset (Fin k)) → Finset (Multiset (Fin r)) :=
    fun D => D.image (Multiset.map emb)
  have hf_inj : Function.Injective (Multiset.map emb) := Multiset.map_injective emb.injective
  have hf_ideal : ∀ D : FullIdeal0BC0 k m, isIdeal0BC0 r m (f D.1) ∧ supp0BC0 (f D.1) = S := by
    intro D
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ hf_inj, D.2.1.1]
    · intro x hx
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨by simpa using (D.2.1.2 x0 hx0).1, ?_⟩
      intro y hyx hy2
      have hmemS : ∀ v ∈ y, v ∈ S := by
        intro v hv
        have hv' : v ∈ x0.map emb := Multiset.mem_of_le hyx hv
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hv'
        exact (e i).2
      let y0 : Multiset (Fin k) := pull y hmemS
      have hy0_map : y0.map emb = y := hpull_map y hmemS
      have hy0_le : y0 ≤ x0 := by
        rw [← Multiset.map_le_map_iff emb.injective, hy0_map]
        exact hyx
      have hy0_card : 2 ≤ y0.card := by
        have := congrArg Multiset.card hy0_map
        rw [Multiset.card_map] at this
        omega
      have hy0D : y0 ∈ D.1 := (D.2.1.2 x0 hx0).2 y0 hy0_le hy0_card
      exact Finset.mem_image.mpr ⟨y0, hy0D, hy0_map⟩
    · ext v
      rw [mem_supp0BC0]
      constructor
      · rintro ⟨x, hx, hvx⟩
        obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hvx
        exact (e i).2
      · intro hvS
        let i : Fin k := e.symm ⟨v, hvS⟩
        have hi : i ∈ supp0BC0 D.1 := by rw [D.2.2]; exact Finset.mem_univ i
        rw [mem_supp0BC0] at hi
        obtain ⟨x0, hx0, hix0⟩ := hi
        refine ⟨x0.map emb, Finset.mem_image.mpr ⟨x0, hx0, rfl⟩, ?_⟩
        refine Multiset.mem_map.mpr ⟨i, hix0, ?_⟩
        change (e (e.symm ⟨v, hvS⟩)).1 = v
        simp
  refine Equiv.ofBijective (fun D => ⟨f D.1, hf_ideal D⟩) ⟨?_, ?_⟩
  · intro D1 D2 hEq
    apply Subtype.ext
    have hEq' : f D1.1 = f D2.1 := congrArg Subtype.val hEq
    ext x0
    constructor
    · intro hx0
      have : x0.map emb ∈ f D2.1 := by rw [← hEq']; exact Finset.mem_image.mpr ⟨x0, hx0, rfl⟩
      obtain ⟨y0, hy0, hyx⟩ := Finset.mem_image.mp this
      rwa [← hf_inj hyx]
    · intro hx0
      have : x0.map emb ∈ f D1.1 := by rw [hEq']; exact Finset.mem_image.mpr ⟨x0, hx0, rfl⟩
      obtain ⟨y0, hy0, hyx⟩ := Finset.mem_image.mp this
      rwa [← hf_inj hyx]
  · intro D
    have hmemS : ∀ x ∈ D.1, ∀ v ∈ x, v ∈ S := by
      intro x hx v hv
      rw [← D.2.2, mem_supp0BC0]
      exact ⟨x, hx, hv⟩
    let D0 : Finset (Multiset (Fin k)) :=
      D.1.attach.image (fun x => pull x.1 (hmemS x.1 x.2))
    have hfD0 : f D0 = D.1 := by
      ext x
      simp only [f, D0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [hpull_map y (hmemS y hy)]
        exact hy
      · intro hx
        exact ⟨_, ⟨x, hx, rfl⟩, hpull_map x (hmemS x hx)⟩
    have hD0_ideal : isIdeal0BC0 k m D0 := by
      refine ⟨?_, ?_⟩
      · have := congrArg Finset.card hfD0
        rw [Finset.card_image_of_injective _ hf_inj, D.2.1.1] at this
        exact this
      · intro x0 hx0
        have hxD : x0.map emb ∈ D.1 := by rw [← hfD0]; exact Finset.mem_image.mpr ⟨x0, hx0, rfl⟩
        refine ⟨by simpa using (D.2.1.2 _ hxD).1, ?_⟩
        intro y0 hy0 hy2
        have hymapD : y0.map emb ∈ D.1 :=
          (D.2.1.2 _ hxD).2 (y0.map emb) (Multiset.map_le_map hy0) (by simpa using hy2)
        rw [← hfD0] at hymapD
        obtain ⟨z0, hz0, hzy⟩ := Finset.mem_image.mp hymapD
        rwa [← hf_inj hzy]
    have hD0_supp : supp0BC0 D0 = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true, mem_supp0BC0]
      have hiS : (e i).1 ∈ supp0BC0 D.1 := by rw [D.2.2]; exact (e i).2
      rw [mem_supp0BC0] at hiS
      obtain ⟨x, hxD, hix⟩ := hiS
      rw [← hfD0] at hxD
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hxD
      obtain ⟨j, hjx0, hji⟩ := Multiset.mem_map.mp hix
      have : j = i := emb.injective hji
      subst this
      exact ⟨x0, hx0, hjx0⟩
    exact ⟨⟨D0, hD0_ideal, hD0_supp⟩, Subtype.ext hfD0⟩

private lemma idealCount_eq_sum0BC0 (r m : ℕ) :
    Nat.card {D : Finset (Multiset (Fin r)) // isIdeal0BC0 r m D} =
      ∑ k ∈ Finset.range (2 * m + 1), r.choose k * Nat.card (FullIdeal0BC0 k m) := by
  have := finite_isIdeal0BC0 r m
  let fiber (S : Finset (Fin r)) :=
    {D : Finset (Multiset (Fin r)) // isIdeal0BC0 r m D ∧ supp0BC0 D = S}
  have hfin_fib : ∀ S : Finset (Fin r), Finite (fiber S) :=
    fun S => Finite.of_injective
      (fun x : fiber S => (⟨x.1, x.2.1⟩ : {D : Finset (Multiset (Fin r)) // isIdeal0BC0 r m D}))
      (fun a b h => by cases a; cases b; simp at h; subst h; rfl)
  have : ∀ S : Finset (Fin r), Fintype (fiber S) := fun S => Fintype.ofFinite (fiber S)
  have heq : {D : Finset (Multiset (Fin r)) // isIdeal0BC0 r m D} ≃
      Σ k : Fin (2 * m + 1), Σ S : {S : Finset (Fin r) // S.card = k.1}, fiber S.1 := {
    toFun := fun D =>
      ⟨⟨(supp0BC0 D.1).card, Nat.lt_succ_of_le (card_supp_le_two_mul D.2)⟩,
        ⟨supp0BC0 D.1, rfl⟩, ⟨D.1, D.2, rfl⟩⟩
    invFun := fun x => ⟨x.2.2.1, x.2.2.2.1⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨k, hk⟩, ⟨S, hS⟩, ⟨D, hD, hsupp⟩⟩
      cases hsupp
      cases hS
      rfl
  }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ S : {S : Finset (Fin r) // S.card = k}, Fintype.card (fiber S.1))]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hfib : ∀ S : {S : Finset (Fin r) // S.card = k},
      Fintype.card (fiber S.1) = Nat.card (FullIdeal0BC0 k m) := by
    intro S
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (mapIdealEquiv0BC0 S.1 S.2)).symm
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  have hpow : Fintype.card {S : Finset (Fin r) // S.card = k} =
      ((Finset.univ : Finset (Fin r)).powersetCard k).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact {
      toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma perm_smul_fullIdeal0BC0 {k m : ℕ} (σ : Equiv.Perm (Fin k)) (D : FullIdeal0BC0 k m) :
    isIdeal0BC0 k m (D.1.image (Multiset.map σ)) ∧
      supp0BC0 (D.1.image (Multiset.map σ)) = Finset.univ := by
  have hmap_inj : Function.Injective (Multiset.map σ) := Multiset.map_injective σ.injective
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ hmap_inj, D.2.1.1]
  · intro x hx
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨by simpa using (D.2.1.2 x0 hx0).1, ?_⟩
    intro y hyx hy2
    let y0 : Multiset (Fin k) := y.map σ.symm
    have hy0_map : y0.map σ = y := by simp [y0, Multiset.map_map]
    have hy0_le : y0 ≤ x0 := by
      rw [← Multiset.map_le_map_iff σ.injective, hy0_map]
      exact hyx
    have hy0D : y0 ∈ D.1 := (D.2.1.2 x0 hx0).2 y0 hy0_le (by simpa [y0] using hy2)
    exact Finset.mem_image.mpr ⟨y0, hy0D, hy0_map⟩
  · ext v
    simp only [Finset.mem_univ, iff_true, mem_supp0BC0]
    have hv : σ.symm v ∈ supp0BC0 D.1 := by rw [D.2.2]; exact Finset.mem_univ _
    rw [mem_supp0BC0] at hv
    obtain ⟨x0, hx0, hvx0⟩ := hv
    exact ⟨x0.map σ, Finset.mem_image.mpr ⟨x0, hx0, rfl⟩,
      Multiset.mem_map.mpr ⟨σ.symm v, hvx0, σ.apply_symm_apply v⟩⟩

private def permAction0BC0 (k m : ℕ) : MulAction (Equiv.Perm (Fin k)) (FullIdeal0BC0 k m) where
  smul σ D := ⟨D.1.image (Multiset.map σ), perm_smul_fullIdeal0BC0 σ D⟩
  one_smul D := by
    apply Subtype.ext
    change D.1.image (Multiset.map (Equiv.refl (Fin k))) = D.1
    ext x
    simp
  mul_smul σ τ D := by
    apply Subtype.ext
    change D.1.image (Multiset.map (σ * τ)) = (D.1.image (Multiset.map τ)).image (Multiset.map σ)
    ext x
    simp [Finset.mem_image, Multiset.map_map]

private lemma count_map_of_inj0BC0 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x : Multiset α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (x.map f).count (f a) = x.count a := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    simp [Multiset.count_cons, hf.eq_iff, ih]

private lemma ker_pair_unique0BC0 {k m : ℕ} (D : FullIdeal0BC0 k m)
    {σ : Equiv.Perm (Fin k)} (hfix : ∀ x ∈ D.1, x.map σ = x)
    {v : Fin k} (hv : σ v ≠ v) {x : Multiset (Fin k)} (hxD : x ∈ D.1) (hvx : v ∈ x) :
    x = v ::ₘ σ v ::ₘ 0 := by
  have hcv : x.count v = 1 := by
    have hpos : 1 ≤ x.count v := Multiset.count_pos.mpr hvx
    by_contra hne
    have h2 : 2 ≤ x.count v := by omega
    have hle : (v ::ₘ v ::ₘ 0) ≤ x := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases hav : a = v
      · subst hav; simp [h2]
      · simp [hav]
    have hvvD : (v ::ₘ v ::ₘ 0) ∈ D.1 := (D.2.1.2 x hxD).2 _ hle (by simp)
    have hvv := hfix _ hvvD
    have hmem : σ v ∈ (v ::ₘ v ::ₘ 0 : Multiset (Fin k)) := by
      rw [← hvv]; simp
    simp at hmem
    exact hv hmem
  have hcw : x.count (σ v) = 1 := by
    have h1 : (x.map σ).count (σ v) = x.count v := count_map_of_inj0BC0 x σ σ.injective v
    rw [hfix x hxD, hcv] at h1
    exact h1
  ext a
  by_cases hav : a = v
  · subst hav; simp [hcv, Ne.symm hv]
  · by_cases haw : a = σ v
    · subst haw; simp [hcw, hv]
    · simp only [Multiset.count_cons, hav, haw, ↓reduceIte, Multiset.count_zero, add_zero]
      by_contra hca
      have hax : a ∈ x := Multiset.count_pos.mp (Nat.pos_of_ne_zero hca)
      have hle : (v ::ₘ a ::ₘ 0) ≤ x := by
        rw [Multiset.le_iff_count]
        intro b
        by_cases hbv : b = v
        · subst hbv; simp [Ne.symm hav, hcv]
        · by_cases hba : b = a
          · subst hba; simp [hbv]; exact Multiset.count_pos.mpr hax
          · simp [hbv, hba]
      have hvaD : (v ::ₘ a ::ₘ 0) ∈ D.1 := (D.2.1.2 x hxD).2 _ hle (by simp)
      have hva := hfix _ hvaD
      have hmem : σ v ∈ (v ::ₘ a ::ₘ 0 : Multiset (Fin k)) := by
        rw [← hva]; simp
      simp at hmem
      rcases hmem with h1 | h2
      · exact hv h1
      · exact haw h2.symm

private lemma eq_pow_two_of_prime_dvd0BC0 :
    ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p = 2) → ∃ e : ℕ, n = 2 ^ e := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos hprime
    by_cases hn1 : n = 1
    · exact ⟨0, by simp [hn1]⟩
    · have hp : n.minFac.Prime := Nat.minFac_prime hn1
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have h2 : n.minFac = 2 := hprime _ hp hdvd
      rw [h2] at hdvd
      obtain ⟨q, rfl⟩ := hdvd
      have hqpos : 0 < q := by omega
      have hqlt : q < 2 * q := by omega
      obtain ⟨e, he⟩ := ih q hqlt hqpos (fun p hp hpd => hprime p hp (dvd_mul_of_dvd_right hpd 2))
      exact ⟨e + 1, by rw [he, pow_succ']⟩

private lemma card_stabilizer_dvd0BC0 {k m : ℕ} (D : FullIdeal0BC0 k m) :
    @Nat.card (@MulAction.stabilizer (Equiv.Perm (Fin k)) (FullIdeal0BC0 k m) _ (permAction0BC0 k m) D) ∣
      2 ^ m * m.factorial := by
  let : MulAction (Equiv.Perm (Fin k)) (FullIdeal0BC0 k m) := permAction0BC0 k m
  let H := MulAction.stabilizer (Equiv.Perm (Fin k)) D
  have hmemD : ∀ (g : H) (x : D.1), x.1.map g.1 ∈ D.1 := by
    intro g x
    have hg : D.1.image (Multiset.map g.1) = D.1 := congrArg Subtype.val g.2
    have h1 : x.1.map g.1 ∈ D.1.image (Multiset.map g.1) := Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩
    rwa [hg] at h1
  let Φ : H →* Equiv.Perm D.1 := {
    toFun := fun g => {
      toFun := fun x => ⟨x.1.map g.1, hmemD g x⟩
      invFun := fun x => ⟨x.1.map g.1.symm, hmemD g⁻¹ x⟩
      left_inv := fun x => Subtype.ext (by simp [Multiset.map_map])
      right_inv := fun x => Subtype.ext (by simp [Multiset.map_map])
    }
    map_one' := by ext x; simp
    map_mul' := fun g1 g2 => by ext x; simp [Multiset.map_map]
  }
  have hcard_H : Nat.card H = Nat.card Φ.ker * Nat.card Φ.range := by
    have h1 := Subgroup.card_mul_index Φ.ker
    rw [← h1]
    congr 1
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ)
  rw [hcard_H]
  refine mul_dvd_mul ?_ ?_
  · have hfix : ∀ g : Φ.ker, ∀ x ∈ D.1, x.map g.1.1 = x := by
      intro g x hx
      have hg : Φ g.1 = 1 := g.2
      have := congrArg (fun p : Equiv.Perm D.1 => (p ⟨x, hx⟩).1) hg
      simpa [Φ] using this
    have hsq : ∀ g : Φ.ker, g * g = 1 := by
      intro g
      apply Subtype.ext
      apply Subtype.ext
      refine Equiv.Perm.ext fun v => ?_
      by_cases hv : g.1.1 v = v
      · simp [Equiv.Perm.mul_apply, hv]
      · have hvs : v ∈ supp0BC0 D.1 := by rw [D.2.2]; exact Finset.mem_univ v
        rw [mem_supp0BC0] at hvs
        obtain ⟨x, hxD, hvx⟩ := hvs
        have hx_eq := ker_pair_unique0BC0 D (hfix g) hv hxD hvx
        have hmap := hfix g x hxD
        rw [hx_eq] at hmap
        have hmem : g.1.1 (g.1.1 v) ∈ (v ::ₘ g.1.1 v ::ₘ 0 : Multiset (Fin k)) := by
          rw [← hmap]; simp
        simp at hmem
        rcases hmem with h1 | h2
        · simpa [Equiv.Perm.mul_apply] using h1
        · exfalso; exact hv h2
    have : Fintype Φ.ker := Fintype.ofFinite _
    have hprime : ∀ p : ℕ, p.Prime → p ∣ Nat.card Φ.ker → p = 2 := by
      intro p hp hdvd
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := Φ.ker) p (by rwa [← Nat.card_eq_fintype_card])
      have h2 : orderOf g ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by simpa [sq] using hsq g)
      rw [hg] at h2
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    let ind : Φ.ker → (D.1 → Bool) :=
      fun g x => decide (∃ v ∈ x.1, g.1.1 v ≠ v)
    have hind : Function.Injective ind := by
      intro g1 g2 hEq
      apply Subtype.ext
      apply Subtype.ext
      refine Equiv.Perm.ext fun v => ?_
      have hvs : v ∈ supp0BC0 D.1 := by rw [D.2.2]; exact Finset.mem_univ v
      rw [mem_supp0BC0] at hvs
      obtain ⟨x, hxD, hvx⟩ := hvs
      have hxEq : ind g1 ⟨x, hxD⟩ = ind g2 ⟨x, hxD⟩ := congrFun hEq ⟨x, hxD⟩
      simp only [ind, decide_eq_decide] at hxEq
      by_cases h1 : g1.1.1 v = v
      · by_contra hne
        have h2 : g2.1.1 v ≠ v := by intro hc; exact hne (h1.trans hc.symm)
        have hx2 := ker_pair_unique0BC0 D (hfix g2) h2 hxD hvx
        have hex1 : ∃ u ∈ x, g1.1.1 u ≠ u := hxEq.mpr ⟨v, hvx, h2⟩
        obtain ⟨u, hux, hu1⟩ := hex1
        rw [hx2] at hux
        simp at hux
        rcases hux with rfl | rfl
        · exact hu1 h1
        · have hx1 := ker_pair_unique0BC0 D (hfix g1) hu1 hxD (by rw [hx2]; simp)
          have hmem : g1.1.1 (g2.1.1 v) ∈ (v ::ₘ g2.1.1 v ::ₘ 0 : Multiset (Fin k)) := by
            rw [← hx2, hx1]; simp
          simp at hmem
          rcases hmem with heq1 | heq2
          · exact h2 (g1.1.1.injective (heq1.trans h1.symm))
          · exact hu1 heq2
      · have hx1 := ker_pair_unique0BC0 D (hfix g1) h1 hxD hvx
        have hex2 : ∃ u ∈ x, g2.1.1 u ≠ u := hxEq.mp ⟨v, hvx, h1⟩
        obtain ⟨u, hux, hu2⟩ := hex2
        have hmap2 := hfix g2 x hxD
        rw [hx1] at hux hmap2
        have hv2_mem : g2.1.1 v ∈ (v ::ₘ g1.1.1 v ::ₘ 0 : Multiset (Fin k)) := by
          rw [← hmap2]; simp
        simp at hv2_mem
        rcases hv2_mem with hv2 | hv2
        · exfalso
          simp at hux
          rcases hux with rfl | rfl
          · exact hu2 hv2
          · have hw2_mem : g2.1.1 (g1.1.1 v) ∈ (v ::ₘ g1.1.1 v ::ₘ 0 : Multiset (Fin k)) := by
              rw [← hmap2]; simp
            simp at hw2_mem
            rcases hw2_mem with hA | hB
            · exact h1 (g2.1.1.injective (hA.trans hv2.symm))
            · exact hu2 hB
        · exact hv2.symm
    have hcard_le : Nat.card Φ.ker ≤ 2 ^ m := by
      have hle := Nat.card_le_card_of_injective ind hind
      simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, D.2.1.1] using hle
    obtain ⟨e, he⟩ := eq_pow_two_of_prime_dvd0BC0 (Nat.card Φ.ker) Nat.card_pos hprime
    rw [he] at hcard_le ⊢
    exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard_le)
  · have hdvd := Subgroup.card_subgroup_dvd_card Φ.range
    have hperm : Nat.card (Equiv.Perm D.1) = m.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe, D.2.1.1]
    rwa [hperm] at hdvd

private lemma factorial_dvd_card_fullIdeal0BC0 (k m : ℕ) :
    k.factorial ∣ 2 ^ m * m.factorial * Nat.card (FullIdeal0BC0 k m) := by
  let : MulAction (Equiv.Perm (Fin k)) (FullIdeal0BC0 k m) := permAction0BC0 k m
  have := finite_fullIdeal0BC0 k m
  have := Fintype.ofFinite (FullIdeal0BC0 k m)
  let : Setoid (FullIdeal0BC0 k m) := MulAction.orbitRel (Equiv.Perm (Fin k)) (FullIdeal0BC0 k m)
  classical
  have hsum : Nat.card (FullIdeal0BC0 k m) =
      ∑ ω : MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (FullIdeal0BC0 k m),
        Nat.card (MulAction.orbit (Equiv.Perm (Fin k)) ω.out) := by
    rw [Nat.card_eq_fintype_card]
    have heq : FullIdeal0BC0 k m ≃
        Σ ω : MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (FullIdeal0BC0 k m),
          MulAction.orbit (Equiv.Perm (Fin k)) ω.out := {
      toFun := fun D => ⟨Quotient.mk' D, by
        have hrel : MulAction.orbitRel (Equiv.Perm (Fin k)) (FullIdeal0BC0 k m) D (Quotient.mk' D).out :=
          Quotient.exact (Quotient.out_eq (Quotient.mk' D)).symm
        exact ⟨D, MulAction.mem_orbit_iff.mpr (MulAction.orbitRel_apply.mp hrel)⟩⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨ω, ⟨D, hD⟩⟩
        have hq : Quotient.mk' D = ω := by
          rw [← Quotient.out_eq ω]
          exact Quotient.sound (MulAction.orbitRel_apply.mpr hD)
        subst hq
        rfl
    }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    refine Finset.sum_congr rfl (fun ω _ => (Nat.card_eq_fintype_card).symm)
  rw [hsum, Finset.mul_sum]
  refine Finset.dvd_sum ?_
  intro ω _
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin k)) ω.out
  have hG : Fintype.card (Equiv.Perm (Fin k)) = k.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [hG, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at horb
  obtain ⟨q, hq⟩ := card_stabilizer_dvd0BC0 ω.out
  refine ⟨q, ?_⟩
  calc 2 ^ m * m.factorial * Nat.card (MulAction.orbit (Equiv.Perm (Fin k)) ω.out)
      = Nat.card (MulAction.stabilizer (Equiv.Perm (Fin k)) ω.out) * q *
          Nat.card (MulAction.orbit (Equiv.Perm (Fin k)) ω.out) := by rw [hq]
    _ = (Nat.card (MulAction.orbit (Equiv.Perm (Fin k)) ω.out) *
          Nat.card (MulAction.stabilizer (Equiv.Perm (Fin k)) ω.out)) * q := by ring
    _ = k.factorial * q := by rw [horb]

private lemma descFactorial_prod_eq_desc0BC0 (r k : ℕ) :
    (∏ i ∈ Finset.range k, ((r : ℚ) - (i : ℚ))) = (r.descFactorial k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    by_cases hkr : k ≤ r
    · push_cast [Nat.cast_sub hkr]; ring
    · have h0 : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0]
      simp

private lemma descFactorial_prod_eq0BC0 (r k : ℕ) :
    (∏ i ∈ Finset.range k, ((r : ℚ) - (i : ℚ))) = (r.choose k : ℚ) * (k.factorial : ℚ) := by
  rw [descFactorial_prod_eq_desc0BC0]
  exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose r k).trans (Nat.mul_comm _ _)

theorem wishpool_solution : wishpool_target_prop := by
  dsimp [wishpool_target_prop]
  let coeffN (m k : ℕ) : ℕ :=
    (2 ^ m * m.factorial * Nat.card (FullIdeal0BC0 k m)) / k.factorial
  let polyZ (m : ℕ) : Polynomial ℤ :=
    ∑ k ∈ Finset.range (2 * m + 1),
      Polynomial.C (coeffN m k : ℤ) * ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℤ))
  refine ⟨fun m => (polyZ m).map (Int.castRingHom ℚ), ?_, ?_, ?_⟩
  · intro m r
    rw [Polynomial.eval_map]
    simp only [polyZ, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_finsetProd, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C, Int.coe_castRingHom, Int.cast_natCast]
    have hprod : ∀ k, (∏ i ∈ Finset.range k, ((r : ℚ) - (i : ℚ))) =
        (r.choose k : ℚ) * (k.factorial : ℚ) := descFactorial_prod_eq0BC0 r
    simp_rw [hprod]
    change _ = 2 ^ m * (m.factorial : ℚ) * (Nat.card {D : Finset (Multiset (Fin r)) // isIdeal0BC0 r m D} : ℚ)
    rw [idealCount_eq_sum0BC0, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hdvd := factorial_dvd_card_fullIdeal0BC0 k m
    have hmul : coeffN m k * k.factorial = 2 ^ m * m.factorial * Nat.card (FullIdeal0BC0 k m) :=
      Nat.div_mul_cancel hdvd
    have hmulQ : (coeffN m k : ℚ) * (k.factorial : ℚ) =
        (2 : ℚ) ^ m * (m.factorial : ℚ) * (Nat.card (FullIdeal0BC0 k m) : ℚ) := by
      exact_mod_cast hmul
    calc (coeffN m k : ℚ) * ((r.choose k : ℚ) * (k.factorial : ℚ))
        = (r.choose k : ℚ) * ((coeffN m k : ℚ) * (k.factorial : ℚ)) := by ring
      _ = (r.choose k : ℚ) * ((2 : ℚ) ^ m * (m.factorial : ℚ) * (Nat.card (FullIdeal0BC0 k m) : ℚ)) := by
          rw [hmulQ]
      _ = 2 ^ m * (m.factorial : ℚ) * ((r.choose k * Nat.card (FullIdeal0BC0 k m) : ℕ) : ℚ) := by
          push_cast; ring
  · intro m
    refine Polynomial.natDegree_map_le.trans ?_
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, ?_⟩
    intro k hk
    have hk' : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℤ)).natDegree
        ≤ ∑ _i ∈ Finset.range k, 1 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact (Polynomial.natDegree_X_sub_C (i : ℤ)).le
      _ = k := by simp
      _ ≤ 2 * m := hk'
  · intro m z
    by_cases hz : z ≤ 2 * m
    · simp only [hz, ↓reduceIte]
      refine ⟨(polyZ m).coeff (2 * m - z), ?_⟩
      simp [Polynomial.coeff_map]
    · simp only [hz, ↓reduceIte]
      exact ⟨0, by simp⟩
